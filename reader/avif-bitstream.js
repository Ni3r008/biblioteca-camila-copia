'use strict';

/*
 * Narrow AV1-in-AVIF preflight. This does NOT decode AV1 or validate frame syntax.
 * It requires a still-image OBU arrangement with one sequence header and one
 * OBU_FRAME, then extracts coded maximum dimensions before a browser decoder runs.
 * The browser decoder remains responsible for validating the frame payload.
 *
 * The sequence-header dimensions are a hard upper bound on frame dimensions.
 * Requiring them to equal ispe means a forged undersized ispe cannot hide a
 * larger coded frame. Exact decoded dimensions still need the post-decode
 * comparison already performed by the caller.
 */
const DEFAULT_LIMITS = Object.freeze({ maxEdge: 32768, maxPixels: 30_000_000, maxBytes: 30 * 1024 * 1024 });

function invalid(message) { throw new Error(`AV1 preflight: ${message}`); }

class BitReader {
  constructor(bytes) { this.bytes = bytes; this.bit = 0; }
  read(n) {
    if (!Number.isInteger(n) || n < 0 || n > 32 || this.bit + n > this.bytes.length * 8) invalid('truncated sequence header');
    let value = 0;
    for (let i = 0; i < n; i++, this.bit++) value = value * 2 + ((this.bytes[this.bit >> 3] >> (7 - (this.bit & 7))) & 1);
    return value;
  }
  flag() { return this.read(1) === 1; }
  uvlc() {
    let leading = 0;
    while (this.read(1) === 0) {
      if (++leading >= 32) invalid('unsupported UVLC value');
    }
    return leading ? (2 ** leading - 1) + this.read(leading) : 0;
  }
}

function sequenceMaxDimensions(payload) {
  const b = new BitReader(payload);
  const profile = b.read(3);
  const stillPicture = b.flag();
  const reduced = b.flag();
  if (profile > 2 || !stillPicture) invalid('unsupported profile or non-still sequence');

  let decoderModel = false, bufferDelayBits = 0;
  if (reduced) {
    b.read(5); // seq_level_idx[0]
  } else {
    if (b.flag()) { // timing_info_present_flag
      b.read(32); b.read(32);
      if (b.flag()) b.uvlc(); // equal_picture_interval
      decoderModel = b.flag();
      if (decoderModel) {
        bufferDelayBits = b.read(5) + 1;
        b.read(32); // num_units_in_decoding_tick
        b.read(5);  // buffer_removal_time_length_minus_1
        b.read(5);  // frame_presentation_time_length_minus_1
      }
    }
    const initialDisplayDelay = b.flag();
    const opCount = b.read(5) + 1;
    if (opCount !== 1) invalid('multiple operating points are unsupported');
    for (let i = 0; i < opCount; i++) {
      const operatingPointIdc = b.read(12);
      const level = b.read(5);
      if (level > 23) invalid('reserved sequence level');
      if (level > 7) b.read(1); // seq_tier
      if (decoderModel && b.flag()) {
        b.read(bufferDelayBits); b.read(bufferDelayBits); b.read(1);
      }
      if (initialDisplayDelay && b.flag()) b.read(4);
      if (operatingPointIdc !== 0) invalid('layered operating points are unsupported');
    }
  }

  const widthBits = b.read(4) + 1;
  const heightBits = b.read(4) + 1;
  return { width: b.read(widthBits) + 1, height: b.read(heightBits) + 1 };
}

function parseObus(bytes) {
  const obus = [];
  let p = 0;
  while (p < bytes.length) {
    if (obus.length >= 4) invalid('too many OBUs');
    const header = bytes[p++];
    if ((header & 0x81) !== 0) invalid('reserved OBU header bits are set');
    const type = (header >> 3) & 15;
    const extension = !!(header & 4);
    const hasSize = !!(header & 2);
    if (!hasSize) invalid('OBU without explicit size');
    let temporalId = 0, spatialId = 0;
    if (extension) {
      if (p >= bytes.length) invalid('truncated OBU extension');
      const ext = bytes[p++];
      temporalId = ext >> 5;
      spatialId = (ext >> 3) & 3;
      if (ext & 7) invalid('reserved extension bits are set');
    }
    if (temporalId || spatialId) invalid('temporal/spatial layers are unsupported');
    let size = 0, shift = 0, lebBytes = 0, byte;
    do {
      if (p >= bytes.length || lebBytes === 8) invalid('invalid OBU size');
      byte = bytes[p++];
      size += (byte & 127) * (2 ** shift);
      shift += 7; lebBytes++;
      if (!Number.isSafeInteger(size)) invalid('OBU size overflow');
    } while (byte & 128);
    if (lebBytes > 1 && size < 2 ** (7 * (lebBytes - 1))) invalid('non-canonical OBU size');
    if (size > bytes.length - p) invalid('truncated OBU payload');
    obus.push({ type, payload: bytes.subarray(p, p + size) });
    p += size;
  }
  if (p !== bytes.length) invalid('trailing bytes');
  return obus;
}

/**
 * Validate an AV1 coded item payload against its AVIF ispe declaration.
 * @param {Uint8Array} bytes AV1 item data (not the outer ISO-BMFF file)
 * @param {number} declaredWidth ispe width
 * @param {number} declaredHeight ispe height
 * @param {{maxEdge?:number,maxPixels?:number}} limits caller's pre-decode limits
 * @returns {{width:number,height:number,frameObus:1}}
 */
function validateAv1StillItem(bytes, declaredWidth, declaredHeight, limits = {}) {
  if (!(bytes instanceof Uint8Array) || bytes.length === 0) invalid('empty or non-byte input');
  const maxEdge = limits.maxEdge ?? DEFAULT_LIMITS.maxEdge;
  const maxPixels = limits.maxPixels ?? DEFAULT_LIMITS.maxPixels;
  const maxBytes = limits.maxBytes ?? DEFAULT_LIMITS.maxBytes;
  if (!Number.isSafeInteger(maxEdge) || maxEdge < 1 || !Number.isSafeInteger(maxPixels) || maxPixels < 1 || !Number.isSafeInteger(maxBytes) || maxBytes < 1) invalid('invalid safety limits');
  if (bytes.length > maxBytes) invalid('item payload exceeds byte limit');
  if (!Number.isSafeInteger(declaredWidth) || !Number.isSafeInteger(declaredHeight) || declaredWidth < 1 || declaredHeight < 1) invalid('invalid ispe dimensions');

  const obus = parseObus(bytes);
  let index = 0;
  if (obus[0]?.type === 2) {
    if (obus[0].payload.length !== 0) invalid('invalid temporal delimiter');
    index++;
  }
  if (obus.length - index !== 2 || obus[index]?.type !== 1 || obus[index + 1]?.type !== 6) {
    invalid('expected one sequence header and one frame OBU');
  }
  if (!obus[index].payload.length || !obus[index + 1].payload.length) invalid('empty sequence/frame OBU');

  const dims = sequenceMaxDimensions(obus[index].payload);
  const pixels = dims.width * dims.height;
  if (!Number.isSafeInteger(pixels) || dims.width > maxEdge || dims.height > maxEdge || pixels > maxPixels) invalid('sequence maximum exceeds pre-decode limits');
  if (dims.width !== declaredWidth || dims.height !== declaredHeight) invalid('sequence maximum does not match ispe');
  return { ...dims, frameObus: 1 };
}

const api = Object.freeze({ validateAv1StillItem, sequenceMaxDimensions, DEFAULT_LIMITS });
if (typeof module === 'object' && module.exports) module.exports = api;
if (typeof window === 'object') Object.defineProperty(window, 'AvifBitstream', { value: api, enumerable: false, configurable: false, writable: false });
