'use strict';
// Somente leitura local: valida CBZ em memória; sem OAuth, Picker, fetch, armazenamento ou rede.
(function(root){
const LIMIT=25*1024*1024, ENTRY_LIMIT=30*1024*1024, TOTAL_LIMIT=200*1024*1024;
function crc32(bytes){let crc=0xffffffff;for(const b of bytes){crc^=b;for(let i=0;i<8;i++)crc=(crc>>>1)^(-(crc&1)&0xedb88320);}return (crc^0xffffffff)>>>0;}
// Decode DEFLATE incrementally: never trust the advertised uncompressed size.
async function boundedInflate(raw, record, activeCheck){
 const input=raw.subarray(record.dataOffset,record.dataOffset+record.compressed), magic=record.method===0?'\x00\x00':record.method===8?'\x08\x00':'';
 if(!(input instanceof Uint8Array)||!['\x00\x00','\x08\x00'].includes(magic))throw Error('Compressão ZIP não suportada.');
 if(magic==='\x00\x00'){if(input.length!==record.expanded)throw Error('Tamanho de imagem inconsistente.');return input.slice();}
 if(typeof DecompressionStream!=='function')throw Error('Descompactação segura indisponível neste navegador.');
 let stream;try{stream=new Blob([input]).stream().pipeThrough(new DecompressionStream('deflate-raw'));}catch{throw Error('Descompactação segura indisponível neste navegador.');}
 const reader=stream.getReader(), chunks=[];let count=0;
 try{for(;;){const part=await reader.read();activeCheck();if(part.done)break;count+=part.value.length;if(count>record.expanded||count>ENTRY_LIMIT)throw Error('Imagem excede o tamanho permitido.');chunks.push(part.value);}}catch(err){try{await reader.cancel();}catch{}throw err;}
 if(count!==record.expanded)throw Error('Tamanho de imagem inconsistente.');const result=new Uint8Array(count);let offset=0;for(const c of chunks){result.set(c,offset);offset+=c.length;}return result;
}
// Examine os registros originais antes de JSZip normalizar nomes ou agrupar entradas.
// Somente ZIP clássico, disco único, registros contíguos e nomes UTF-8 inequívocos.
function validateRawZip(bytes){
 const fail=()=>{throw Error('Conteúdo CBZ inválido ou estrutura ZIP não suportada.');};
 if(!(bytes instanceof Uint8Array)||bytes.length<22||bytes.length>LIMIT)fail();
 const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength), len=bytes.length;
 const ok=(p,n)=>Number.isSafeInteger(p)&&Number.isSafeInteger(n)&&p>=0&&n>=0&&p+n<=len;
 const u16=p=>{if(!ok(p,2))fail();return v.getUint16(p,true);};
 const u32=p=>{if(!ok(p,4))fail();return v.getUint32(p,true);};
 const extras=(p,n)=>{if(!ok(p,n))fail();const end=p+n;while(p<end){if(p+4>end)fail();const id=u16(p),sz=u16(p+2);p+=4;if(p+sz>end||id===1||id===0x7075)fail();p+=sz;}};
 // Confirme a posição física de EOCD; não aceite marcadores ambíguos no comentário.
 let end=-1;for(let p=Math.max(0,len-65557);p<=len-22;p++){if(u32(p)===0x06054b50&&p+22+u16(p+20)===len){if(end!==-1)fail();end=p;}}
 if(end<0||u16(end+4)!==0||u16(end+6)!==0)fail();
 // JSZip procura a última assinatura EOCD mesmo dentro do comentário; não divergir dele.
 for(let q=end+1;q+4<=len;q++)if(u32(q)===0x06054b50)fail();
 const count=u16(end+10), csize=u32(end+12), coff=u32(end+16);
 if(count===0xffff||u16(end+8)!==count||count===0||count>501||csize===0xffffffff||coff===0xffffffff||coff+csize!==end)fail();
 const decoder=new TextDecoder('utf-8',{fatal:true}), records=[], names=new Set();let p=coff,total=0;
 for(let i=0;i<count;i++){
  if(!ok(p,46)||u32(p)!==0x02014b50)fail();
  const version=u16(p+6), flags=u16(p+8), method=u16(p+10), crc=u32(p+16), compressed=u32(p+20), expanded=u32(p+24);
  const nl=u16(p+28),xl=u16(p+30),cl=u16(p+32), disk=u16(p+34), attr=u32(p+38), off=u32(p+42), made=u16(p+4);
  if(version>=45||(flags&~0x080e)!==0||![0,8].includes(method)||disk!==0||compressed===0xffffffff||expanded===0xffffffff||off===0xffffffff||expanded>ENTRY_LIMIT||!nl||!ok(p+46,nl+xl+cl)||p+46+nl+xl+cl>end)fail();
  if(method===0&&compressed!==expanded)fail();if(expanded===0&&crc!==0)fail();
  extras(p+46+nl,xl);let name;try{name=decoder.decode(bytes.subarray(p+46,p+46+nl));}catch{fail();}
  const dir=name.endsWith('/'), components=(dir?name.slice(0,-1):name).split('/');
  if(!name||name.startsWith('/')||/[\\\\:\u0000-\u001f\u007f]/.test(name)||components.some(s=>!s||s==='.'||s==='..'))fail();
  const key=components.join('/').normalize('NFC').toLowerCase();if(names.has(key))fail();names.add(key);
  const unix=(made>>>8)===3, kind=(attr>>>16)&0xf000;
  if((attr&16)&&!dir)fail();if(unix&&kind&&kind!==(dir?0x4000:0x8000))fail();
  if(dir&&(compressed!==0||expanded!==0))fail();
  total+=expanded;if(total>TOTAL_LIMIT)fail();
  records.push({off,version,flags,method,crc,compressed,expanded,name,nameBytes:bytes.subarray(p+46,p+46+nl)});
  p+=46+nl+xl+cl;
 }
 if(p!==end)fail();
 records.sort((a,b)=>a.off-b.off);let next=0;
 for(let i=0;i<records.length;i++){
  const r=records[i], q=r.off, boundary=i+1<records.length?records[i+1].off:coff;
  if(q!==next||!ok(q,30)||u32(q)!==0x04034b50||u16(q+4)!==r.version||u16(q+6)!==r.flags||u16(q+8)!==r.method)fail();
  const lc=u32(q+14),ls=u32(q+18),lu=u32(q+22),nl=u16(q+26),xl=u16(q+28);
  if(nl!==r.nameBytes.length||!ok(q+30,nl+xl)||q+30+nl+xl>boundary)fail();
  for(let j=0;j<nl;j++)if(bytes[q+30+j]!==r.nameBytes[j])fail();
  extras(q+30+nl,xl);
  if(r.flags&8){if((lc!==0&&lc!==r.crc)||(ls!==0&&ls!==r.compressed)||(lu!==0&&lu!==r.expanded))fail();}
  else if(lc!==r.crc||ls!==r.compressed||lu!==r.expanded)fail();
  const data=q+30+nl+xl, finish=data+r.compressed;if(finish>boundary||!ok(data,r.compressed))fail();r.dataOffset=data;
  if(r.flags&8){const remain=boundary-finish;if(remain!==12&&remain!==16)fail();let d=finish;if(remain===16){if(u32(d)!==0x08074b50)fail();d+=4;}if(u32(d)!==r.crc||u32(d+4)!==r.compressed||u32(d+8)!==r.expanded)fail();}
  else if(finish!==boundary)fail();
  next=boundary;
 }
 if(next!==coff)fail();return new Map(records.map(r=>[r.name,r]));
}

async function openLocalCbz(file, JSZip, localDecodeImage, activeCheck=()=>{}){
  if(!file||typeof file.name!=='string'||!file.name.toLowerCase().endsWith('.cbz')||!Number.isSafeInteger(file.size)||file.size<1||file.size>LIMIT||typeof file.arrayBuffer!=='function'||typeof localDecodeImage!=='function')throw Error('Escolha um arquivo CBZ local de até 25 MiB.');
  activeCheck();let raw;try{raw=new Uint8Array(await file.arrayBuffer());}catch{activeCheck();throw Error('Não foi possível ler o arquivo local.');}activeCheck();
  if(raw.length!==file.size)throw Error('Tamanho do arquivo local inconsistente.');if(raw.length<4||raw[0]!==0x50||raw[1]!==0x4b||raw[2]!==3||raw[3]!==4)throw Error('Conteúdo CBZ inválido.');
  const rawEntries=validateRawZip(raw);activeCheck();let zip;try{zip=await JSZip.loadAsync(raw);}catch{throw Error('Conteúdo CBZ inválido.');}activeCheck();
  const files=Object.values(zip.files).filter(f=>!f.dir);if(files.length>501||files.length!==[...rawEntries.values()].filter(r=>!r.name.endsWith('/')).length)throw Error('O CBZ tem arquivos demais ou estrutura inconsistente.');let total=0;const entries=[];
  for(const f of files){if((f.unsafeOriginalName&&f.unsafeOriginalName!==f.name)||f.name.startsWith('/')||f.name.includes('\\')||f.name.split('/').some(x=>x==='..'||x==='.'||!x))throw Error('Arquivo inválido ou nome inseguro no CBZ.');const record=rawEntries.get(f.name);if(!record)throw Error('Arquivo inválido ou nome inseguro no CBZ.');if(/^comicinfo\.xml$/i.test(f.name)){const n=record.expanded;if(!Number.isSafeInteger(n)||n<0||n>ENTRY_LIMIT)throw Error('Arquivo ComicInfo inválido.');total+=n;if(total>TOTAL_LIMIT)throw Error('Arquivos descompactados excedem 200 MiB.');continue;}if(!/\.(jpe?g|png|webp|avif)$/i.test(f.name))throw Error('Formato de imagem inválido ou não permitido nesta prévia. Use PNG, JPEG, WEBP ou AVIF estático.');
   const n=record.expanded;if(!Number.isSafeInteger(n)||n<0||n>ENTRY_LIMIT)throw Error('Arquivo inválido ou nome inseguro no CBZ.');total+=n;if(total>TOTAL_LIMIT)throw Error('Arquivos descompactados excedem 200 MiB.');entries.push({name:f.name,record});}
  if(!entries.length||entries.length>500)throw Error('O CBZ precisa ter entre 1 e 500 imagens.');entries.sort((a,b)=>new Intl.Collator('pt-BR',{numeric:true}).compare(a.name,b.name));const pages=[];let encodedBytes=0;
  for(const entry of entries){activeCheck();const record=entry.record;let data;try{data=await boundedInflate(raw,record,activeCheck);}catch(err){activeCheck();throw Error('Imagem corrompida ou descompactação segura indisponível no CBZ.');}activeCheck();if(data.length!==record.expanded||crc32(data)!==(record.crc>>>0))throw Error('Imagem corrompida no CBZ.');if(data.length===0)continue;const ext=entry.name.split('.').pop().toLowerCase(),mime=ext==='jpg'||ext==='jpeg'?'image/jpeg':ext==='webp'?'image/webp':ext==='avif'?'image/avif':'image/png';
   encodedBytes+=data.length;if(encodedBytes>128*1024*1024)throw Error('Imagens codificadas excedem 128 MiB neste capítulo.');let dimensions;try{dimensions=await localDecodeImage(data,mime);}catch{activeCheck();throw Error('Imagem inválida ou acima dos limites nesta prévia.');}activeCheck();if(!dimensions||!Number.isSafeInteger(dimensions.width)||!Number.isSafeInteger(dimensions.height))throw Error('Dimensões de imagem inválidas.');pages.push({data,mime,width:dimensions.width,height:dimensions.height});}
  if(!pages.length)throw Error('Este CBZ não contém imagens com conteúdo para exibir.');activeCheck();const name=file.name.replace(/\.cbz$/i,'')||'Capítulo';return {name,pages};
 }
const api=Object.freeze({openLocalCbz});
if(typeof module==='object'&&module.exports)module.exports=api;
if(typeof window==='object')Object.defineProperty(window,'LocalCbz',{value:api,enumerable:false,configurable:false,writable:false});
})(typeof window!=='undefined'?window:globalThis);
