
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const enc=encodeURIComponent;
const EXT={image:'jpg jpeg png gif webp bmp svg ico heic avif',video:'mp4 mkv webm mov avi 3gp m4v',audio:'mp3 wav ogg m4a aac flac opus amr',doc:'txt md prop log ini cfg conf csv tsv rtf',code:'js ts json xml html htm css sh py rc java kt c cpp h smali yml yaml toml php lua sql bashrc profile',archive:'zip rar 7z tar gz tgz bz2 xz',pdf:'pdf',sheet:'xlsx xls ods',apk:'apk apks apkm xapk xpk apkx'};
const X={};Object.keys(EXT).forEach(k=>EXT[k].split(' ').forEach(e=>X[e]=k));
const typeOf=n=>X[(n.includes('.')?n.split('.').pop():'').toLowerCase()]||'file';
const IC={folder:['fa-solid fa-folder','cf'],image:['fa-solid fa-file-image','ci'],video:['fa-solid fa-file-video','cv'],audio:['fa-solid fa-file-audio','ca'],doc:['fa-solid fa-file-lines','cd'],code:['fa-solid fa-file-code','cc'],archive:['fa-solid fa-file-zipper','cz'],pdf:['fa-solid fa-file-pdf','cp'],sheet:['fa-solid fa-file-excel','cd'],apk:['fa-brands fa-android','cd'],file:['fa-solid fa-file','cm']};
IC.afs=['fa-solid fa-box-archive','cz'];
const jp=(p,n)=>(p=='/'?'':p)+'/'+n,dn=p=>p.slice(0,p.lastIndexOf('/'))||'/',bn=p=>p.slice(p.lastIndexOf('/')+1);
const isArchP=p=>typeof p=='string'&&p.startsWith('arch:');const parseArchP=p=>{const r=p.slice(5),i=r.indexOf('::');return i<0?{arch:r,sub:''}:{arch:r.slice(0,i),sub:r.slice(i+2).replace(/^\/+|\/+$/g,'')}};const archUp=p=>{const {arch,sub}=parseArchP(p);if(!sub)return dn(arch);const k=sub.split('/');k.pop();return'arch:'+arch+'::'+k.join('/')};const cleanP=p=>{if(isArchP(p)){const{arch,sub}=parseArchP(p);return'arch:'+cleanP(arch)+'::'+sub}p=('/'+String(p||'/')).replace(/\/+/g,'/');return p.length>1?p.replace(/\/+$/,''):p};

const PF0={theme:'system',black:0,glass:'off',gint:50,perf:'normal',live:0,accent:null,fs:'normal',is:'normal',an:'normal',view:'grid',sort:'name',thumbs:1,appic:1,hid:0,compact:0,def:'/sdcard',ntb:'default',auto:1,wrap:1,htmlDevBar:0,sc:1,orb:30,opt:'dots',selkeep:1,bar:'top',th:'0',cr:'def',crv:12,ccr:'def',fp:'right',fz:'normal',fx:null,fy:null,lay:'a',lk:1,ct:'def',ch:'def',cp:'def',automount:1,ovl:1,keepperm:1,securedel:0,name:'User',nav:'drawer',home:'files',histView:'list',btnMenu:1,btnHist:1,btnSort:1,btnSearch:1,btnTheme:1,btnMore:1,showTabBar:1,showBc:1,ddMode:'small',ddMaxH:220,_ddCompactV2:1,ddW:195,pageMode:1,ptr:1,confirmDel:1,showSizeGrid:0,vibrate:1,autoCloseMenu:1,appLabel:'name'};
try{[['fv_mock_pf','fv_pf'],['fv_mock_fav','fv_fav']].forEach(([o,n])=>{if(localStorage.getItem(n)==null&&localStorage.getItem(o)!=null)localStorage.setItem(n,localStorage.getItem(o))})}catch(e){}
let sv={};try{sv=JSON.parse(localStorage.getItem('fv_pf')||'{}')}catch(e){}
if(!sv._ddCompactV2&&sv.ddMode==='full'){sv.ddMode='small';sv._ddCompactV2=1}
const S={p:'/',pf:{...PF0,...sv},items:[],sres:null,v:[],sel:new Set(),tabs:[{p:'/sdcard',id:1}],tid:1,sm:{},sk:'1|/sdcard',act:0,n:0,sn:0,q:'',cb:null,fav:new Set(),favOnly:false,info:null,tv:Date.now(),err:null,view:'grid',sort:'name',ci:null,bt:[],lpd:0,history:[],histFiltered:[],histFilter:'all',histSearch:'',histSel:new Set()};
S.view=S.pf.view;S.sort=S.pf.sort;
if(S.pf.glass===1)S.pf.glass='blur';if(!S.pf.glass)S.pf.glass='off';
try{S.fav=new Set(JSON.parse(localStorage.getItem('fv_fav')||'[]'))}catch(e){}
const SETTINGS_DIR='/sdcard/Android/media/com.termux';
const SETTINGS_FILE=SETTINGS_DIR+'/phone_settings.json';
let _fsSetReady=false,_fsSetTimer=null,_fsSetBusy=false,_fsSetDirty=false,_fsLastHash='',_fsUpdated=0;
try{_fsUpdated=+(localStorage.getItem('fv_updated')||0)}catch(_){}
function _localState(){
  try{return JSON.parse(localStorage.getItem('fv_state')||'null')}catch(_){return null}
}
function _captureState(){
  const tabs=Array.isArray(S.tabs)&&S.tabs.length?S.tabs.map(t=>cleanP(t.p)):[cleanP(S.pf.def||'/sdcard')];
  const act=Math.max(0,Math.min(S.act||0,tabs.length-1));
  const st={
    lastPath:cleanP(S.p||tabs[act]||'/sdcard'),
    tabs,act,
    cur:S.cur||'files',
    favOnly:!!S.favOnly,
    histFilter:S.histFilter||'all'
  };
  if(typeof DV!=='undefined'&&DV){
    st.dv={uid:+(DV.uid||0),kind:(DV.apps&&DV.apps.kind)||'all',sysMounts:!!DV.sysMounts,ptText:String(DV.ptText||'')};
  }
  if(typeof TPS!=='undefined'&&TPS){
    st.tps={photos:{...TPS.photos},audio:{...TPS.audio},apk:{...TPS.apk}};
  }
  return st;
}
function _stampLocal(st){
  _fsUpdated=Math.max(Date.now(),_fsUpdated+1);
  try{
    localStorage.setItem('fv_pf',JSON.stringify(S.pf));
    localStorage.setItem('fv_fav',JSON.stringify([...S.fav]));
    localStorage.setItem('fv_state',JSON.stringify(st));
    localStorage.setItem('fv_updated',String(_fsUpdated));
  }catch(_){}
  return st;
}
function buildSettingsSnapshot(st){
  const state=st||_captureState();
  return{version:2,updated:_fsUpdated||Date.now(),pf:S.pf,fav:[...S.fav],state};
}
function _applyStateSnapshot(st){
  if(!st||typeof st!=='object')return;
  if(Array.isArray(st.tabs)&&st.tabs.length){
    S.tabs=st.tabs.map((p,i)=>({p:cleanP(p||S.pf.def||'/sdcard'),id:i+1}));
    S.tid=S.tabs.length;
    S.act=Math.max(0,Math.min(+(st.act||0),S.tabs.length-1));
  }else if(st.lastPath){
    S.tabs=[{p:cleanP(st.lastPath),id:1}];S.tid=1;S.act=0;
  }
  if(st.lastPath&&S.tabs[S.act])S.tabs[S.act].p=cleanP(st.lastPath);
  S.favOnly=!!st.favOnly;
  if(st.histFilter){
    S.histFilter=st.histFilter;
    $$('#hist-filters .fchip').forEach(btn=>btn.classList.toggle('active',btn.dataset.filter===S.histFilter));
  }
  if(st.dv&&typeof DV!=='undefined'&&DV){
    if(st.dv.uid!=null)DV.uid=+st.dv.uid||0;
    if(st.dv.kind&&DV.apps)DV.apps.kind=String(st.dv.kind);
    if(typeof st.dv.sysMounts==='boolean'){DV.sysMounts=st.dv.sysMounts;const cb=$('#sy-sysm');if(cb)cb.checked=DV.sysMounts}
    if(typeof st.dv.ptText==='string')DV.ptText=st.dv.ptText;
  }
  if(st.tps&&typeof TPS!=='undefined'&&TPS){
    ['photos','audio','apk'].forEach(k=>{if(st.tps[k]&&typeof st.tps[k]==='object')Object.assign(TPS[k],st.tps[k])});
  }
  if(st.cur)S._restoreCur=String(st.cur);
}
async function ensureSettingsDir(){
  const parts=SETTINGS_DIR.split('/').filter(Boolean);
  let cur='';
  for(const part of parts){
    const par=cur||'/';
    cur=cur+'/'+part;
    if(cur==='/sdcard')continue;
    try{await api.mkdir({dir:par,name:part})}catch(_){}
  }
}
async function writeSettingsFile(force=false){
  if(_fsSetBusy){_fsSetDirty=true;return}
  const snap=buildSettingsSnapshot();
  const bodyObj={...snap};
  const hash=JSON.stringify({pf:bodyObj.pf,fav:bodyObj.fav,state:bodyObj.state});
  if(!force&&hash===_fsLastHash)return;
  _fsSetBusy=true;_fsSetDirty=false;
  const content=JSON.stringify(bodyObj,null,2)+'\n';
  try{
    await api.save({path:SETTINGS_FILE,content,enc:'utf-8'});
    _fsLastHash=hash;_fsSetReady=true;
  }catch(e){
    try{
      await ensureSettingsDir();
      try{await api.touch({dir:SETTINGS_DIR,name:'phone_settings.json'})}catch(_){}
      await api.save({path:SETTINGS_FILE,content,enc:'utf-8'});
      _fsLastHash=hash;_fsSetReady=true;
    }catch(_){}
  }finally{
    _fsSetBusy=false;
    if(_fsSetDirty)queueSettingsSave(200);
  }
}
function flushSettings(keepalive=false){
  if(!_fsSetReady)return;
  clearTimeout(_fsSetTimer);_fsSetTimer=null;
  const snap=buildSettingsSnapshot();
  const hash=JSON.stringify({pf:snap.pf,fav:snap.fav,state:snap.state});
  if(hash===_fsLastHash)return;
  if(keepalive&&typeof fetch==='function'){
    try{
      fetch('/api/save',{method:'POST',credentials:'same-origin',keepalive:true,
        headers:{'Content-Type':'application/json','X-FV':'1','X-FV-Auto':S.pf.automount?'1':'0','X-FV-Ovl':S.pf.ovl?'1':'0'},
        body:JSON.stringify({path:SETTINGS_FILE,content:JSON.stringify(snap,null,2)+'\n',enc:'utf-8'})});
      _fsLastHash=hash;
      return;
    }catch(_){}
  }
  writeSettingsFile(true);
}
function queueSettingsSave(ms=350){
  if(!_fsSetReady)return;
  clearTimeout(_fsSetTimer);
  _fsSetTimer=setTimeout(()=>writeSettingsFile(false),ms);
}
function saveState(){
  if(!_fsSetReady)return;
  _stampLocal(_captureState());
  queueSettingsSave(450);
}
async function loadSettingsFile(){
  let fileData=null,localUpdated=_fsUpdated||0,localSt=_localState();
  try{
    const j=await api.read(SETTINGS_FILE);
    const parsed=JSON.parse(j.content||'{}');
    if(parsed&&typeof parsed==='object')fileData=parsed;
  }catch(_){}
  const fileUpdated=fileData&&Number(fileData.updated)?Number(fileData.updated):0;
  // Intelligent reconciliation: pick the newer authoritative snapshot, merging missing keys from the other
  if(fileData&&(fileUpdated>=localUpdated||!localUpdated)){
    const localPf=S.pf;
    if(fileData.pf&&typeof fileData.pf==='object'){
      const pf={...fileData.pf};
      if(!pf._ddCompactV2&&pf.ddMode==='full'){pf.ddMode='small';pf._ddCompactV2=1}
      S.pf={...PF0,...localPf,...pf};
      if(S.pf.glass===1)S.pf.glass='blur';if(!S.pf.glass)S.pf.glass='off';
      S.view=S.pf.view;S.sort=S.pf.sort;
    }
    if(Array.isArray(fileData.fav))S.fav=new Set(fileData.fav);
    const mergedSt=fileData.state&&typeof fileData.state==='object'?{...(localSt||{}),...fileData.state}:localSt;
    _applyStateSnapshot(mergedSt);
    _fsUpdated=Math.max(fileUpdated,localUpdated);
    try{
      localStorage.setItem('fv_pf',JSON.stringify(S.pf));
      localStorage.setItem('fv_fav',JSON.stringify([...S.fav]));
      if(mergedSt)localStorage.setItem('fv_state',JSON.stringify(mergedSt));
      localStorage.setItem('fv_updated',String(_fsUpdated));
    }catch(_){}
    _fsLastHash=JSON.stringify({pf:S.pf,fav:[...S.fav],state:_captureState()});
    _fsSetReady=true;
    return true;
  }
  // Local state is newer (e.g. unsynced offline edit) or file doesn't exist yet -> keep local and sync to disk
  _applyStateSnapshot(localSt);
  _fsSetReady=true;
  await writeSettingsFile(true);
  return !!localSt;
}
document.addEventListener('visibilitychange',()=>{if(document.hidden)flushSettings(true)});
window.addEventListener('pagehide',()=>flushSettings(true));
window.addEventListener('beforeunload',()=>flushSettings(true));
const save=()=>{_stampLocal(_captureState());queueSettingsSave()};
const ff=()=>{_stampLocal(_captureState());queueSettingsSave()};

/* ---------- formatting ---------- */
const hs=b=>{if(b<1024)return Math.round(b)+' B';const u=['KB','MB','GB','TB'];let i=-1;do{b/=1024;i++}while(b>=1024&&i<3);return(b>=100?b.toFixed(0):b.toFixed(1))+' '+u[i]};
const fd=(t,full)=>{const d=new Date(t*1000),n=new Date();const o=full?{year:'numeric',month:'short',day:'numeric',hour:'2-digit',minute:'2-digit'}:d.getFullYear()==n.getFullYear()?{month:'short',day:'numeric'}:{year:'numeric',month:'short',day:'numeric'};return d.toLocaleString(undefined,o)};
const mode=it=>it.mode&0o7777;
const pstr=(m,d)=>(d?'d':'-')+[6,3,0].map(s=>{const b=m>>s&7;return(b&4?'r':'-')+(b&2?'w':'-')+(b&1?'x':'-')}).join('');
const oct=m=>(m&0o7777).toString(8).padStart(3,'0');
const PKGN=/^[A-Za-z]\w*(?:\.\w+)+$/;
const appKind=it=>{
  if(it.afs)return 0;
  if(!it.d)return it.t=='apk'?1:0;
  const p=dn(it.path),n=it.n;
  if(/^\/(?:data\/(?:data|user\/\d+|user_de\/\d+)|(?:sdcard|storage\/emulated\/\d+|data\/media\/\d+)\/Android\/(?:data|obb|media))$/.test(p))return PKGN.test(n)?2:0;
  if(/^\/data\/app(?:\/~~[^\/]+)?$/.test(p))return n.includes('-')&&PKGN.test(n.split('-')[0])?2:0;
  return /^(?:\/system)?(?:\/(?:system_ext|product|vendor|odm|oem|my_\w+))?\/(?:priv-)?app$/.test(p)?2:0;
};
const apIc=e=>`<span class="apic"><i class="fa-brands fa-android"></i>${S.pf.appic?`<img alt="" loading="lazy" decoding="async" fetchpriority="low" src="/api/appicon?path=${enc(e.path)}&m=${e.m}&b=${e.b}&v=${S.tv}" onload="this.classList.add('ok')" onerror="this.remove()">`:''}</span>`;
const prep=it=>{it.t=it.afs?'afs':it.d?'folder':typeOf(it.n);it.s=it.d?'Folder':hs(it.b);it.ai=appKind(it);return it};

let _bt=0;
function bar(on){const b=$('#bar');if(on){_bt++;if(_bt==1){b.style.transition='none';b.style.width='0';requestAnimationFrame(()=>{b.style.transition='width .4s ease';b.style.width='85%'})}}else{_bt=Math.max(0,_bt-1);if(!_bt){b.style.transition='width .18s';b.style.width='100%';setTimeout(()=>{if(!_bt){b.style.transition='none';b.style.width='0'}},220)}}}
let RMN='';
function toast(t,ms=2200){if(RMN){t+=' · '+RMN;RMN='';ms=Math.max(ms,4600)}const e=$('#toast');e.textContent=t;e.classList.add('on');clearTimeout(toast.t);toast.t=setTimeout(()=>e.classList.remove('on'),ms)}

/* ---------- AnTool API client ---------- */
const api=(()=>{
  const hdrs=()=>({'Content-Type':'application/json','X-FV':'1','X-FV-Auto':S.pf.automount?'1':'0','X-FV-Ovl':S.pf.ovl?'1':'0'});
  const JOB={id:null};
  async function call(method,path,body,sig){
    let r;
    try{r=await fetch(path,{method,credentials:'same-origin',headers:hdrs(),body:body==null?undefined:JSON.stringify(body),signal:sig})}
    catch(e){if(e&&e.name=='AbortError')throw e;throw new Error('Lost connection to AnTool')}
    if(r.status==401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
    let j;try{j=await r.json()}catch(e){throw new Error('Unexpected reply from AnTool (HTTP '+r.status+')')}
    if(j&&j.notes&&j.notes.length)RMN=j.notes.join(' · ');
    if(!j||!j.ok){const e=new Error((j&&j.error)||'Request failed (HTTP '+r.status+')');e.status=r.status;throw e}
    return j;
  }
  /* Long work runs as a server job: poll every 400 ms, show the real message and percent, allow cancel.
     `start` is a job id or a function that starts the job and resolves to {job}; onProgress gets every poll. */
  async function job(start,onProgress){
    const id=typeof start=='function'?(await start()).job:start;
    JOB.id=id;const card=$('#upc'),x=$('#upx');let lastMsg='';
    card.classList.add('on');if(x)x.style.display='';bar(1);
    try{
      for(;;){
        const j=await call('GET','/api/job?id='+enc(id));
        $('#upn').textContent=j.msg||'Working';$('#upp').textContent=Math.round(j.pct)+'%';$('#upb').style.width=j.pct+'%';
        $('#bar').style.width=Math.max(8,Math.min(95,j.pct))+'%';
        if(j.msg&&j.msg!=lastMsg&&j.state=='running'){lastMsg=j.msg;toast(j.msg,1500)}
        if(onProgress)onProgress(j);
        if(j.state=='done'){if(j.result&&j.result.notes&&j.result.notes.length)RMN=j.result.notes.join(' · ');return j.result||{ok:true}}
        if(j.state=='error')throw new Error(j.msg||'Failed');
        if(j.state=='cancelled')throw new Error('Cancelled');
        await new Promise(r=>setTimeout(r,400));
      }
    }finally{card.classList.remove('on');$('#upb').style.width='0';if(x)x.style.display='none';JOB.id=null;bar(0)}
  }
  (()=>{const c=$('#upc');if(!c||$('#upx'))return;const b=document.createElement('button');b.id='upx';b.className='btn btn-g';b.textContent='Cancel';
    b.style.cssText='display:none;margin-top:8px;width:100%';b.addEventListener('click',()=>{if(JOB.id)call('POST','/api/job_cancel',{id:JOB.id}).catch(()=>{})});c.appendChild(b)})();
  const start=async(path,body)=>{const j=await call('POST',path,body);return j.job?job(j.job):j};
  return {
    call,job,start,
    info:()=>call('GET','/api/info'),
    list:async p=>{const j=await call('GET','/api/list?path='+enc(p||'/sdcard'));j.items=j.items.map(prep);return j},
    search:async(base,q,sig)=>{const j=await call('GET','/api/search?base='+enc(base)+'&q='+enc(q),null,sig);j.items=j.items.map(prep);return j},
    mkdir:a=>call('POST','/api/mkdir',a),
    touch:a=>call('POST','/api/touch',a),
    rename:a=>call('POST','/api/rename',a),
    duplicate:a=>call('POST','/api/duplicate',a),
    transfer:(a,move)=>start(move?'/api/move':'/api/copy',{paths:a.paths,dest:a.dest,keep:!!S.pf.keepperm}),
    delete:a=>call('POST','/api/delete',{paths:a.paths,secure:!!S.pf.securedel}),
    chmod:async a=>{const j=await call('POST','/api/chmod',a);if(j.item)prep(j.item);return j},
    chmod_batch:a=>call('POST','/api/chmod_batch',a),
    mounts:()=>call('GET','/api/mounts'),
    remount:a=>call('POST','/api/remount',a),
    read:p=>call('GET','/api/read?path='+enc(p)),
    save:a=>call('POST','/api/save',a),
    zip:a=>start('/api/zip',a),
    batchTargets:a=>call('POST','/api/batch_targets',a),
    batchContent:a=>call('POST','/api/batch_content',a),
    apkInfo:paths=>call('POST','/api/apkinfo',{paths}),
    scan:(root,kind,scope)=>call('GET','/api/scan?root='+enc(root)+'&kind='+kind+'&scope='+scope),
    verify:p=>call('GET','/api/afs/verify?path='+enc(p))
  };
})();


/* ---------- History (API-backed: /api/history, /add, /remove, /clear) ---------- */
const HIST_API={
  list:'/api/history',
  add:'/api/history/add',
  remove:'/api/history/remove',
  clear:'/api/history/clear'
};
const histHdrs=()=>({'Content-Type':'application/json','X-FV':'1'});
async function histFetch(method,url,body){
  const r=await fetch(url,{method,credentials:'same-origin',headers:body==null?{'X-FV':'1'}:histHdrs(),body:body==null?undefined:JSON.stringify(body)});
  if(r.status==401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
  if(!r.ok){const e=await r.json().catch(()=>({}));throw new Error(e.detail||e.error||('HTTP '+r.status))}
  return r.json().catch(()=>({}));
}
async function logHistory(path,name,isDir,action,size){
  try{
    await fetch(HIST_API.add,{
      method:'POST',
      credentials:'same-origin',
      headers:histHdrs(),
      body:JSON.stringify({
        path,
        name:name||bn(path)||path,
        is_dir:!!isDir,
        action:action||'opened',
        size:Number(size)||0,
        timestamp:Date.now()/1000
      })
    });
  }catch(e){console.warn('history log failed:',e)}
}
async function loadHistory(){
  const listEl=$('#hist-list');
  if(listEl)listEl.innerHTML='<div class="sk"></div>'.repeat(8);
  try{
    const data=await histFetch('GET',HIST_API.list);
    S.history=Array.isArray(data.items)?data.items:[];
    const valid=new Set(S.history.map(it=>it.path));
    for(const p of [...S.histSel])if(!valid.has(p))S.histSel.delete(p);
  }catch(e){
    if(listEl)listEl.innerHTML=`<div class="hist-empty"><i class="fa-solid fa-triangle-exclamation fa-3x" style="color:var(--danger)"></i><p>Failed to load history: ${esc(e.message)}</p></div>`;
    return;
  }
  applyHistFilterAndRender();
}
function openHistoryPanel(){
  side(0);sheet(false);
  $('#history-panel').classList.add('on');syncPanels();
  loadHistory();
}
function closeHistoryPanel(){
  clearHistSel();
  $('#history-panel').classList.remove('on');syncPanels();
}
function setHistFilter(filter){
  S.histFilter=filter||'all';
  $$('#hist-filters .fchip').forEach(btn=>btn.classList.toggle('active',btn.dataset.filter===S.histFilter));
  saveState();applyHistFilterAndRender();
}
function matchesHistFilter(item,filter){
  if(filter==='all')return true;
  const ft=item.is_dir?'folder':typeOf(item.name||'');
  const ext=(item.name&&item.name.includes('.'))?item.name.split('.').pop().toLowerCase():'';
  const action=String(item.action||'').toLowerCase();
  switch(filter){
    case 'media':return ft==='video'||ft==='audio'||ft==='image';
    case 'video':return ft==='video';
    case 'audio':return ft==='audio';
    case 'image':return ft==='image';
    case 'html':return !item.is_dir&&(ext==='html'||ext==='htm');
    case 'text':return !item.is_dir&&(ft==='doc'||ft==='code'||ft==='pdf'||ft==='sheet');
    case 'folder':return !!item.is_dir;
    case 'downloaded':return action==='downloaded';
    case 'edited':return action==='renamed'||action==='moved'||action==='edited'||action==='created'||action==='uploaded';
    default:return true;
  }
}
function applyHistFilterAndRender(){
  const q=S.histSearch.trim().toLowerCase();
  S.histFiltered=S.history.filter(item=>{
    if(!matchesHistFilter(item,S.histFilter))return false;
    if(q&&!String(item.name||'').toLowerCase().includes(q)&&!String(item.path||'').toLowerCase().includes(q))return false;
    return true;
  });
  const meta=$('#hist-meta');
  if(meta){
    const total=S.history.length,shown=S.histFiltered.length;
    meta.textContent=(S.histFilter==='all'&&!q)?`${total} item${total===1?'':'s'}`:`${shown} of ${total} items`;
  }
  updateHistSelUI();
  renderHistory();
}
function renderHistory(){
  const el=$('#hist-list');if(!el)return;
  const vbtn=$('#hist-view-btn'),hv=S.pf.histView||'list';
  if(vbtn)vbtn.innerHTML=hv==='grid'?'<i class="fa-solid fa-list"></i>':'<i class="fa-solid fa-grip"></i>';
  const list=S.histFiltered;
  if(!list.length){
    el.className='';
    el.innerHTML=`<div class="hist-empty"><i class="fa-solid fa-clock-rotate-left fa-3x" style="color:var(--border)"></i><p>${S.history.length?'No history items match this filter':'No history yet — open or download files to track them here'}</p></div>`;
    return;
  }
  el.className=hv==='grid'?'fgrid':'flist';
  el.innerHTML=list.map((item,idx)=>{
    const isDir=!!item.is_dir,sel=S.histSel.has(item.path);
    const ft=isDir?'folder':typeOf(item.name||'');
    const [ic,cls]=IC[ft]||IC.file;
    const action=String(item.action||'opened').toLowerCase();
    const actionLabel=action.charAt(0).toUpperCase()+action.slice(1);
    const sizeStr=isDir?'Folder':hs(item.size||0);
    const timeStr=item.timestamp?fd(item.timestamp,1):'';
    const th=(S.pf.thumbs&&ft==='image'&&!isDir)?`<span class="thw"><img loading="lazy" decoding="async" alt="" src="/api/thumb?path=${enc(item.path)}&w=${S.pf.perf=='high'?256:160}&v=${S.tv}" onerror="this.parentNode.remove()"></span>`:'';
    if(hv==='grid'){
      return`<div class="fi${sel?' sel':''}" style="animation-delay:${Math.min(idx,20)*14}ms" data-hidx="${idx}">
        <input type="checkbox" class="cbx" ${sel?'checked':''} data-hact="sel" data-hidx="${idx}">
        <div class="fiw ${cls}" data-hact="sel" data-hidx="${idx}" title="Click to select"><i class="${ic}"></i>${th}<span class="chk"><i class="fa-solid fa-check"></i></span></div>
        <div class="finfo"><div class="fname" data-hact="open" data-hidx="${idx}" title="${esc(item.path)}">${esc(item.name)}</div><span class="hist-badge ${esc(action)}" style="margin:2px 0 0">${esc(actionLabel)}</span></div>
      </div>`;
    }
    return`<div class="fi${sel?' sel':''}" style="animation-delay:${Math.min(idx,20)*14}ms" data-hidx="${idx}">
      <input type="checkbox" class="cbx" ${sel?'checked':''} data-hact="sel" data-hidx="${idx}">
      <div class="fiw ${cls}" data-hact="sel" data-hidx="${idx}" title="Click to select"><i class="${ic}"></i>${th}<span class="chk"><i class="fa-solid fa-check"></i></span></div>
      <div class="finfo">
        <div class="fname" data-hact="open" data-hidx="${idx}">${esc(item.name)}<span class="hist-badge ${esc(action)}">${esc(actionLabel)}</span></div>
        <div class="fm">${esc(sizeStr)}${timeStr?' · '+esc(timeStr):''}</div>
        <div class="hist-path">${esc(item.path)}</div>
      </div>
      <div class="hist-acts">
        <button class="ibtn" title="Go to folder" data-hact="goto" data-hidx="${idx}"><i class="fa-solid fa-folder-open"></i></button>
        <button class="ibtn" title="Remove from history" data-hact="rm" data-hidx="${idx}"><i class="fa-solid fa-eraser"></i></button>
        <button class="ibtn" title="Delete from device" style="color:var(--danger)" data-hact="del" data-hidx="${idx}"><i class="fa-solid fa-trash"></i></button>
      </div>
    </div>`;
  }).join('');
}
function handleHistClick(e){
  const target=e.target.closest('[data-hact]');
  if(!target)return;
  e.stopPropagation();
  const act=target.dataset.hact,idx=parseInt(target.dataset.hidx,10),item=S.histFiltered[idx];
  if(!item)return;
  if(act==='sel')toggleHistSel(item.path);
  else if(act==='open'){
    if(S.histSel.size>0){toggleHistSel(item.path);return}
    openHistoryItem(item);
  }else if(act==='goto'){
    const dir=item.is_dir?item.path:dn(item.path);
    closeHistoryPanel();nav(dir);
  }else if(act==='rm')removeHistoryPaths([item.path]);
  else if(act==='del')deleteHistoryItemsFromDevice([item.path]);
}
function openHistoryItem(item){
  if(item.is_dir){closeHistoryPanel();return nav(item.path)}
  const it=prep({path:item.path,n:item.name||bn(item.path),d:false,b:item.size||0,m:item.timestamp||Math.floor(Date.now()/1000),mode:0o644,o:'-',g:'-',perm:'-rw-r--r--'});
  openItem(it);
}
function toggleHistSearch(){
  const w=$('#hist-search-wrap'),on=w.classList.toggle('on');
  if(on)setTimeout(()=>$('#hist-search-inp')?.focus(),80);
  else clearHistSearch();
}
function clearHistSearch(){
  S.histSearch='';
  const inp=$('#hist-search-inp');if(inp)inp.value='';
  $('#hist-search-wrap').classList.remove('on');
  applyHistFilterAndRender();
}
function toggleHistView(){
  S.pf.histView=(S.pf.histView||'list')==='grid'?'list':'grid';
  save();renderHistory();
}
function toggleHistSel(path){
  S.histSel.has(path)?S.histSel.delete(path):S.histSel.add(path);
  updateHistSelUI();renderHistory();
}
function selectAllHist(){
  S.histFiltered.forEach(it=>S.histSel.add(it.path));
  updateHistSelUI();renderHistory();
}
function clearHistSel(){
  S.histSel.clear();
  updateHistSelUI();renderHistory();
}
function toggleHistSelectAll(){
  const all=S.histFiltered.length>0&&S.histFiltered.every(it=>S.histSel.has(it.path));
  if(all)S.histSel.clear();else S.histFiltered.forEach(it=>S.histSel.add(it.path));
  updateHistSelUI();renderHistory();
}
function updateHistSelUI(){
  const b=$('#hist-sel-tb'),h=$('#hist-hdr'),c=$('#hist-sel-cnt');
  if(!b||!h||!c)return;
  if(S.histSel.size>0){b.classList.add('on');h.style.display='none';c.textContent=S.histSel.size+' selected'}
  else{b.classList.remove('on');h.style.display='';c.textContent='0 selected'}
}
async function removeHistoryPaths(paths){
  if(!paths.length)return;
  try{
    await histFetch('POST',HIST_API.remove,{paths});
    const set=new Set(paths);
    S.history=S.history.filter(it=>!set.has(it.path));
    paths.forEach(p=>S.histSel.delete(p));
    toast(`Removed ${paths.length} from history`);
    applyHistFilterAndRender();
  }catch(e){toast('Failed to remove: '+e.message,4200)}
}
async function deleteHistoryItemsFromDevice(paths){
  if(!paths.length)return;
  dlg(`Delete ${paths.length} item(s) from device?`,'This permanently deletes the real file(s)/folder(s) from storage and removes them from history.','Delete',async()=>{
    let deleted=0;const removed=[];
    try{
      const j=await api.delete({paths});
      const bad=new Set((j.failed||[]).map(f=>f.path));
      deleted=j.done||0;
      paths.forEach(p=>{if(!bad.has(p))removed.push(p)});
      (j.failed||[]).forEach(f=>{if(/not found|no such|404/i.test(f.error||''))removed.push(f.path)});
    }catch(e){toast(e.message,4500)}
    if(removed.length){
      await histFetch('POST',HIST_API.remove,{paths:removed}).catch(()=>{});
      const set=new Set(removed);
      S.history=S.history.filter(it=>!set.has(it.path));
      removed.forEach(p=>S.histSel.delete(p));
    }
    toast(`Deleted ${deleted} item(s) from device`,3200);
    applyHistFilterAndRender();reload();loadInfo();
  },1);
}
function clearAllHistory(){
  dlg('Clear All History?','This clears all saved history. Your files stay safe on the device.','Clear',async()=>{
    try{
      await histFetch('POST',HIST_API.clear,{});
      S.history=[];S.histSel.clear();
      toast('History cleared');
      applyHistFilterAndRender();
    }catch(e){toast('Failed to clear history: '+e.message,4200)}
  },1);
}

async function loadInfo(){
  try{
    const j=await api.info();S.info=j;const s=j.storage;
    if(s){$('#vt').textContent=s.used_gb+' GB of '+s.total_gb+' GB';$('#vm').style.width=s.percent+'%'}
    $('#sbs').textContent=((j.device.manufacturer||'')+' '+(j.device.model||'')).trim()+' · Android '+j.device.android;
    const d=$('#rdot');d.style.background=j.root?'var(--accent)':'var(--text2)';d.title=j.root_text||'';
  }catch(e){}
}

/* ---------- browsing ---------- */
const pool=()=>S.sres||S.items;
function vis(){
  const q=S.q.trim().toLowerCase(),s=S.sort;
  return pool().filter(it=>(S.sres||S.pf.hid||!it.n.startsWith('.'))&&(!S.sres||!q||it.n.toLowerCase().includes(q))&&(!S.favOnly||S.fav.has(it.path))).sort((a,b)=>b.d-a.d||(s=='size'?b.b-a.b:s=='date'?b.m-a.m:s=='type'?a.t.localeCompare(b.t):0)||a.n.localeCompare(b.n,undefined,{numeric:true}));
}
function skel(){const g=$('#fg');g.className=S.view=='grid'?'fgrid':'flist';g.innerHTML='<div class="sk"></div>'.repeat(12)}
function chrome(){
  const _mm=(typeof window._atMountForPath==='function')?window._atMountForPath(S.p):null;
  if(_mm){
    const rel=S.p===_mm.mount_dir?'':S.p.slice(_mm.mount_dir.length+1);
    const aseg=_mm.archive.split('/').filter(Boolean),sseg=rel.split('/').filter(Boolean);
    let c='';
    $('#hn').textContent=sseg.length?sseg[sseg.length-1]:bn(_mm.archive);
    let bc=`<span class="bci" data-go="/">/</span>`;
    aseg.forEach((s,i)=>{c+='/'+s;const last=i==aseg.length-1;bc+=`<span class="bcs">›</span><span class="bci${last&&!sseg.length?' cur':''}" data-go="${esc(last?_mm.mount_dir:c)}">${esc(s)}</span>`});
    let sc='';
    sseg.forEach((s,i)=>{sc+=(sc?'/':'')+s;const last=i==sseg.length-1;bc+=`<span class="bcs">›</span><span class="bci${last?' cur':''}" data-go="${esc(_mm.mount_dir+'/'+sc)}">${esc(s)}</span>`});
    $('#bc').innerHTML=bc;
    $('#bc').scrollLeft=1e5;
    document.title=bn(_mm.archive)+(sseg.length?'/'+sseg[sseg.length-1]:'')+' · FileVault';
  }else if(isArchP(S.p)){
    const{arch,sub}=parseArchP(S.p),aseg=arch.split('/').filter(Boolean),sseg=sub.split('/').filter(Boolean);
    let c='';
    $('#hn').textContent=sseg.length?sseg[sseg.length-1]:bn(arch);
    let bc=`<span class="bci" data-go="/">/</span>`;
    aseg.forEach((s,i)=>{c+='/'+s;const last=i==aseg.length-1;bc+=`<span class="bcs">›</span><span class="bci${last&&!sseg.length?' cur':''}" data-go="${esc(last?'arch:'+arch+'::':c)}">${esc(s)}</span>`});
    let sc='';
    sseg.forEach((s,i)=>{sc+=(sc?'/':'')+s;const last=i==sseg.length-1;bc+=`<span class="bcs">›</span><span class="bci${last?' cur':''}" data-go="${esc('arch:'+arch+'::'+sc)}">${esc(s)}</span>`});
    $('#bc').innerHTML=bc;
    $('#bc').scrollLeft=1e5;
    document.title=bn(arch)+(sseg.length?'/'+sseg[sseg.length-1]:'')+' · FileVault';
  }else{
    const seg=S.p.split('/').filter(Boolean);let c='';
    $('#hn').textContent=S.p=='/'?'FileVault':S.p=='/sdcard'?'Internal Storage':seg[seg.length-1];
    $('#bc').innerHTML=`<span class="bci${seg.length?'':' cur'}" data-go="/">/</span>`+seg.map((s,i)=>{c+='/'+s;return`<span class="bcs">›</span><span class="bci${i==seg.length-1?' cur':''}" data-go="${esc(c)}">${esc(s)}</span>`}).join('');
    $('#bc').scrollLeft=1e5;
    document.title=(S.p=='/'?'/':bn(S.p))+' · FileVault';
  }
  $('#tabs').classList.toggle('single-tab',S.tabs.length<2);$('#tabs').innerHTML=S.tabs.map((t,i)=>{
    const _tm=(typeof window._atMountForPath==='function')?window._atMountForPath(t.p):null;
    if(_tm){return`<div class="tab${i==S.act?' active':''}" data-a="tab" data-i="${i}"><i class="fa-solid fa-box-archive"></i><span>${esc(bn(_tm.archive))}</span><i class="fa-solid fa-xmark x" data-a="tabx" data-i="${i}"></i></div>`}
    if(isArchP(t.p)){const{arch}=parseArchP(t.p);return`<div class="tab${i==S.act?' active':''}" data-a="tab" data-i="${i}"><i class="fa-solid fa-box-archive"></i><span>${esc(bn(arch))}</span><i class="fa-solid fa-xmark x" data-a="tabx" data-i="${i}"></i></div>`}
    const s=t.p.split('/').filter(Boolean);
    return`<div class="tab${i==S.act?' active':''}" data-a="tab" data-i="${i}"><i class="fa-solid ${s.length?'fa-folder':'fa-hdd'}"></i><span>${s.length?esc(s[s.length-1]):'Root'}</span><i class="fa-solid fa-xmark x" data-a="tabx" data-i="${i}"></i></div>`}).join('')+'<button class="tab-new" data-a="ntab">+</button>';
  $('#up').classList.toggle('hidden',S.p=='/');
}
const _CHUNK=60;
function _fiHTML(it,i,L){
  const[f,c]=IC[it.t]||IC.file,m=it.isArch?0:mode(it);
  const meta=S.sres?esc(dn(it.path)):it.isArch?(it.d?'Folder · Archive':esc(it.s)):L?esc(it.perm)+' · '+esc(it.s)+' · '+fd(it.m):(S.pf.showSizeGrid?(it.d?'Folder':esc(it.s)):oct(m));
  const th=(!it.isArch&&S.pf.thumbs&&it.t=='image'&&!it.d)?`<span class="thw"><img loading="lazy" decoding="async" alt="" src="/api/thumb?path=${enc(it.path)}&w=${S.pf.perf=='high'?256:160}&v=${S.tv}" onerror="this.parentNode.remove()"></span>`:(!it.isArch&&S.pf.appic&&it.ai)?`<span class="thw ap"><img loading="lazy" decoding="async" fetchpriority="low" alt="" src="/api/appicon?path=${enc(it.path)}${it.d?'&k=d':'&m='+it.m+'&b='+it.b}&v=${S.tv}" onload="this.parentNode.classList.add('ok')" onerror="this.parentNode.remove()"></span>`:'';
  const dots=it.isArch?'':`<button class="dots" data-a="dots" data-i="${i}"><i class="fa-solid fa-ellipsis-vertical"></i></button>`;
  return`<div class="fi" data-i="${i}" style="animation-delay:${Math.min(i%_CHUNK,20)*12}ms">${dots}<div class="fiw ${c}" data-a="isel"><i class="${f}"></i>${th}<span class="chk"><i class="fa-solid fa-check"></i></span>${S.fav.has(it.path)?'<i class="fa-solid fa-star fav"></i>':''}</div><div class="finfo"><div class="fname" title="${esc(it.n)}">${esc(it.n)}</div><div class="fm">${meta}</div></div></div>`;
}
function _appendMore(){
  const g=$('#fg'),L=S.view=='list';
  if(!S.v||S._rc>=S.v.length)return;
  const more=document.getElementById('fg-more');if(more)more.remove();
  const next=Math.min(S._rc+_CHUNK,S.v.length);
  let html='';for(let i=S._rc;i<next;i++)html+=_fiHTML(S.v[i],i,L);
  g.insertAdjacentHTML('beforeend',html);
  S._rc=next;
  if(S._rc<S.v.length)_addMoreBtn(g);
}
function _addMoreBtn(g){
  const b=document.createElement('button');
  b.id='fg-more';b.type='button';
  b.style.cssText='grid-column:1/-1;margin:10px auto 18px;padding:9px 18px;border-radius:10px;border:1px solid var(--border);background:var(--surface);color:var(--text2);font-size:.82rem;cursor:pointer;display:block';
  b.textContent=`Showing ${S._rc} of ${S.v.length} · Load more`;
  b.onclick=_appendMore;
  g.appendChild(b);
}
function _wireChunkScroll(){
  const fc=$('#fc');if(!fc||fc.dataset.atChunk)return;
  fc.dataset.atChunk='1';
  fc.addEventListener('scroll',()=>{
    if(!S.v||S._rc>=S.v.length)return;
    if(fc.scrollTop+fc.clientHeight>=fc.scrollHeight-420)_appendMore();
  },{passive:true});
}
function render(){
  const g=$('#fg'),L=S.view=='list';g.className=L?'flist':'fgrid';S.v=vis();
  _wireChunkScroll();
  if(S.err){g.className='';g.innerHTML=`<div class="errbox"><i class="fa-solid fa-triangle-exclamation fa-3x"></i><p>${esc(S.err)}</p><div class="m-acts" style="justify-content:center">${S.p!='/'?'<button class="btn btn-a" data-a="up">Go up</button>':''}<button class="btn btn-g" data-a="refresh">Retry</button></div></div>`;selUI();return}
  if(!S.v.length){S._rc=0;g.innerHTML=`<div style="grid-column:1/-1;text-align:center;padding:60px 0;color:var(--text2)"><i class="fa-solid fa-folder-open fa-3x" style="color:var(--border)"></i><p style="margin-top:10px">${S.q.trim()?'No matches':'Empty folder'}</p></div>`;selUI();return}
  S._rc=Math.min(_CHUNK,S.v.length);
  let html='';for(let i=0;i<S._rc;i++)html+=_fiHTML(S.v[i],i,L);
  g.innerHTML=html;
  if(S._rc<S.v.length)_addMoreBtn(g);
  selUI();
}
async function nav(p,keep){
  p=cleanP(p);
  if(!keep)S.tabs[S.act].p=p;S.p=p;S.err=null;selSwap(p);sclose();chrome();skel();const n=++S.n;bar(1);
  if(isArchP(p)){
    try{
      const{arch,sub}=parseArchP(p);
      if(!window.AnToolListArchive)throw new Error('Archive loader unavailable');
      const j=await window.AnToolListArchive(arch,sub);if(n!=S.n)return;
      S.items=j.items||[];S.sres=null;S.afs='';S.afsn=0;S.sel=new Set();
      chrome();render();
    }catch(e){if(n!=S.n)return;S.items=[];S.sres=null;S.err=e.message;chrome();render()}
    finally{bar(0)}
    return;
  }
  try{
    const j=await api.list(p);if(n!=S.n)return;
    S.p=j.path;S.tabs[S.act].p=j.path;S.items=j.items;S.sres=null;S.afs=j.afs||'';S.afsn=j.afs_parts||0;
    const have=new Set(S.items.map(i=>i.path));S.sel=new Set([...S.sel].filter(x=>have.has(x)));
    chrome();render();saveState();
    if(j.path)logHistory(j.path,bn(j.path)||j.path,true,'folder',0);
  }catch(e){if(n!=S.n)return;S.items=[];S.sres=null;S.err=e.message;chrome();render()}
  finally{bar(0)}
}
async function reload(){
  const n=++S.n,fc=$('#fc'),top=fc.scrollTop;
  try{
    const j=await api.list(S.p);if(n!=S.n)return;
    S.items=j.items;S.err=null;S.sres=null;S.afs=j.afs||'';S.afsn=j.afs_parts||0;
    const have=new Set(S.items.map(i=>i.path));S.sel=new Set([...S.sel].filter(x=>have.has(x)));
    render();fc.scrollTop=top;
    if(S.q.trim())doSearch(S.q);
  }catch(e){if(n==S.n){S.items=[];S.err=e.message;render()}}
}
const refresh=()=>nav(S.p,1);
async function doSearch(q){
  q=q.trim();if(!q)return;const n=++S.sn;
  if(S.sa)S.sa.abort();const ac=S.sa=new AbortController();bar(1);
  try{const j=await api.search(S.p,q,ac.signal);if(n!=S.sn||q!=S.q.trim())return;S.sres=j.items;render();if(j.truncated)toast('Showing the first '+j.items.length+' matches',2600)}
  catch(e){if(e&&e.name=='AbortError')return;if(n==S.sn)toast(e.message,3500)}
  finally{if(S.sa===ac)S.sa=null;bar(0)}
}
const side=o=>{$('#sb').classList.toggle('on',!!o);$('#sov').classList.toggle('on',!!o)};
function sheet(o){$('#sheet').classList.toggle('open',o);$('#sov2').classList.toggle('on',o);$('#fi').style.transform=o?'rotate(45deg)':''}
function sclose(){$('#sbar').classList.remove('on');if(S.q){S.q='';$('#sq').value='';S.sres=null;++S.sn;clearTimeout(S.st);if(S.items.length)render()}}

async function mut(fn,okmsg){
  bar(1);let j;
  try{j=await fn();if(j&&j.failed&&j.failed.length)toast((j.done||0)+' done, '+j.failed.length+' failed: '+j.failed[0].error,6500);else if(okmsg)toast(typeof okmsg=='function'?okmsg(j):okmsg)}catch(e){toast(e.message,5200)}
  finally{bar(0)}
  await reload();loadInfo();return j;
}

const selItems=()=>pool().filter(i=>S.sel.has(i.path));
function tsel(it){S.sel.has(it.path)?S.sel.delete(it.path):S.sel.add(it.path);selUI()}
function selBar(){const n=S.sel.size;$('#stb').classList.toggle('on',n>0);$('#sc').textContent=n+' selected';document.body.classList.toggle('selmode',n>0)}
function selSwap(p){
  if(!S.pf.selkeep){S.sel.clear();S.sm={};S.sk=null;selBar();return}
  if(S.sk!=null)S.sm[S.sk]=new Set(S.sel);
  S.sk=S.tabs[S.act].id+'|'+p;S.sel=new Set(S.sm[S.sk]||[]);selBar();
}
function selUI(){
  selBar();
  [...$('#fg').children].forEach((e,i)=>{const it=S.v[i];if(it&&e.classList.contains('fi'))e.classList.toggle('sel',S.sel.has(it.path))});
}
function clip(a,cut){S.cb={paths:a.map(i=>i.path),cut};S.sel.clear();selUI();$('#pf').classList.add('on');toast(a.length+(a.length>1?' items ':' item ')+(cut?'cut':'copied'))}

let _dlgCleanup=null;
function closeDlg(){
  $('#dlg').classList.remove('on');
  if(_dlgCleanup){const c=_dlgCleanup;_dlgCleanup=null;c()}
}
function dlg(t,b,ok,fn,dg,onClose){
  if(_dlgCleanup){const c=_dlgCleanup;_dlgCleanup=null;c()}
  $('#dt').textContent=t;$('#db').innerHTML=b;const o=$('#dok');o.textContent=ok;o.className='btn '+(dg?'btn-d':'btn-a');
  _dlgCleanup=typeof onClose==='function'?onClose:null;
  o.onclick=()=>{const c=_dlgCleanup;_dlgCleanup=null;$('#dlg').classList.remove('on');fn&&fn()};
  $('#db').scrollTop=0;$('#dlg').classList.add('on');setTimeout(()=>$('#db input')?.focus(),60);
}
let _ddEl=null,_ddWasOpen=false;
function closeDD(){const c=$('#cx');if(c)c.style.display='none';_ddEl=null}
function menu(h,b){
  const c=$('#cx');
  if(_ddWasOpen&&_ddEl===b){closeDD();_ddWasOpen=false;return}
  _ddWasOpen=false;
  c.innerHTML=h;c.style.display='block';_ddEl=b;
  const r=b.getBoundingClientRect(),w=c.offsetWidth,hh=Math.min(c.scrollHeight,c.offsetHeight||c.scrollHeight);
  c.style.left=Math.max(8,Math.min(r.right-w,innerWidth-w-8))+'px';
  const below=innerHeight-r.bottom-10,above=r.top-10;
  if(below>=Math.min(hh,160)||below>=above){c.style.top=(r.bottom+4)+'px'}
  else{c.style.top=Math.max(8,r.top-Math.min(hh,above)-4)+'px'}
  c.scrollTop=0;
}
const di=(a,i,l,x='',c='')=>`<div class="di${c}" data-a="${a}" ${x}><i class="fa-solid ${i}"></i>${l}</div>`;
const sep='<div class="di-sep"></div>';

function newDlg(fold){
  dlg(fold?'New Folder':'Create Item',(fold?'':'<div class="seg-row"><button class="seg-btn active" data-a="nt" data-v="0">Folder</button><button class="seg-btn" data-a="nt" data-v="1">File</button></div>')+'<input class="inp" id="dv" placeholder="Name">','Create',()=>{
    const n=$('#dv').value.trim();if(!n)return;const f=!fold&&$('#db .seg-btn.active').dataset.v=='1';
    mut(async()=>{const j=await(f?api.touch({dir:S.p,name:n}):api.mkdir({dir:S.p,name:n}));logHistory(j.path||jp(S.p,n),n,!f,'created',0);return j},f?'File created':'Folder created')});
}
function renDlg(it){
  dlg('Rename','<input class="inp" id="dv">','Rename',()=>{
    const n=$('#dv').value.trim();if(!n||n==it.n)return;
    mut(async()=>{const j=await api.rename({path:it.path,new_name:n});if(S.fav.delete(it.path)){S.fav.add(j.path);ff()};logHistory(j.path||jp(dn(it.path),n),n,!!it.d,'renamed',it.b||0);return j},'Renamed')});
  const v=$('#dv');v.value=it.n;v.select();
}
function del(a){
  if(!a.length)return;
  const run=()=>{const ps=a.map(x=>x.path);mut(async()=>{const j=await api.delete({paths:ps});const bad=new Set((j.failed||[]).map(f=>f.path));ps.forEach(p=>{if(!bad.has(p)){S.sel.delete(p);S.fav.delete(p)}});ff();return j},j=>'Deleted '+j.done+(j.done==1?' item':' items'))};
  if(!S.pf.confirmDel)return run();
  dlg('Delete',`Permanently delete ${a.length>1?a.length+' items':esc(a[0].n)}? This cannot be undone.`,'Delete',run,1);
}
function gotoDlg(){dlg('Go to','<input class="inp" id="dv" placeholder="/sdcard/DCIM">','Go',()=>{let v=$('#dv').value.trim();if(!v)return;nav(v)})}

/* permissions */
const P={m:0,sp:0,d:0,it:null,busy:0};
function paint(){
  $$('.pb').forEach(b=>b.classList.toggle('on',!!(P.m&b.dataset.b)));
  $$('.pre button').forEach(b=>b.classList.toggle('on',parseInt(b.dataset.v,8)==P.m));
  $('#ps').textContent=pstr(P.m,P.d);if(document.activeElement!==$('#po'))$('#po').value=oct(P.m);
  $('#ph').textContent=P.m&2?'Warning: world-writable mode':'';
}
function openPerm(it){
  Object.assign(P,{m:mode(it)&0o777,sp:mode(it)&0o7000,d:it.d,it,busy:0});
  $('#pn').innerHTML=`${esc(it.n)}<br>owner ${esc(it.o)} · group ${esc(it.g)} · ${esc(it.s)}`;
  $('#pmx').innerHTML='<i></i><b>Read</b><b>Write</b><b>Exec</b>'+['Owner','Group','Others'].map((r,a)=>`<span>${r}</span>`+'rwx'.split('').map((l,c)=>`<button class="pb" data-a="bit" data-b="${1<<(8-a*3-c)}">${l}</button>`).join('')).join('');
  $('#prl').style.display=it.d?'flex':'none';$('#prc').checked=false;$('#pwo').value='';$('#pkp').checked=false;
  $('#pg').style.display='none';$('#pst').textContent='';$('#pap').disabled=false;$('#pap').textContent='Apply';
  paint();$('#pmo').classList.add('on');
}
const closePerm=()=>{if(!P.busy)$('#pmo').classList.remove('on')};
async function applyPerm(){
  if(P.busy)return;P.busy=1;
  const it=P.it,pb=$('#pg i'),st=$('#pst'),rec=it.d&&$('#prc').checked,m=oct(P.m|P.sp),ow=$('#pwo').value.trim(),kp=$('#pkp').checked;
  $('#pg').style.display='none';
  st.textContent='Applying permissions…';$('#pap').disabled=true;$('#pap').textContent='Applying…';
  try{
    const j=await api.chmod({path:it.path,mode:m,recursive:rec,owner:ow,keep:kp});
    P.busy=0;$('#pmo').classList.remove('on');
    toast('Permissions set to '+m+(ow?' · owner '+ow:'')+(rec?' (recursive)':'')+(j.note?' · '+j.note:''),3600);
  }catch(e){P.busy=0;$('#pap').disabled=false;$('#pap').textContent='Apply';$('#pg').style.display='none';st.textContent='';toast(e.message,5200);return}
  reload();
}

/* Batch Permissions */
const BP={scope:'sel',busy:0};
function bpSeg(){
  const n=S.sel.size,m=S.items.length;
  $('#bpsc').innerHTML=`<button class="seg-btn${BP.scope=='sel'?' active':''}" data-a="bpseg" data-v="sel"${n?'':' disabled style="opacity:.4"'}>Selected (${n})</button><button class="seg-btn${BP.scope=='all'?' active':''}" data-a="bpseg" data-v="all">This folder (${m})</button>`;
  $('#bpn').textContent=BP.scope=='sel'?n+(n==1?' selected item':' selected items'):'Every item directly inside '+S.p;
}
function openBP(){
  if(BP.busy)return;
  BP.scope=S.sel.size?'sel':'all';
  ['#bpf','#bpd','#bpo'].forEach(i=>$(i).value='');$('#bprc').checked=false;
  $('#bpg').style.display='none';$('#bpst').textContent='';$('#bpap').disabled=false;$('#bpap').textContent='Apply';
  bpSeg();$('#bpm').classList.add('on');
}
const closeBP=()=>{if(!BP.busy)$('#bpm').classList.remove('on')};
async function bpApply(){
  if(BP.busy)return;
  const fm=$('#bpf').value.trim(),dm=$('#bpd').value.trim(),ow=$('#bpo').value.trim(),rec=$('#bprc').checked;
  const ps=BP.scope=='sel'?[...S.sel]:S.items.map(i=>i.path);
  if(!ps.length){toast('Nothing to change');return}
  if(!fm&&!dm&&!ow){toast('Enter a files mode, a folders mode or an owner');return}
  BP.busy=1;$('#bpap').disabled=true;$('#bpap').textContent='Applying…';
  try{
    const j=await api.chmod_batch({paths:ps,file_mode:fm,dir_mode:dm,owner:ow,recursive:rec});
    BP.busy=0;$('#bpm').classList.remove('on');
    toast('Permissions updated on '+j.done+(j.done==1?' item':' items')+(j.failed&&j.failed.length?' · '+j.failed.length+' failed: '+j.failed[0].error:''),j.failed&&j.failed.length?6000:2200);S.sel.clear();selUI();
  }catch(e){BP.busy=0;$('#bpap').disabled=false;$('#bpap').textContent='Apply';$('#bpg').style.display='none';toast(e.message,5200)}
  reload();
}

/* Partitions */
async function mlistLoad(){
  const box=$('#mlist');if(!box)return;
  let j;try{j=await api.mounts()}catch(e){box.textContent=e.message;return}
  box.innerHTML=`<div class="s-isub" style="margin-bottom:8px">Mount table · Auto-mount is ${j.auto?'ON':'OFF'} · Overlay fallback is ${j.overlay?'ON':'OFF'}.</div>`
    +j.mounts.map(m=>`<div class="mrow"><div class="mi"><b>${esc(m.mp)}</b> <span class="${m.ro?'mro':'mrw'}">${m.ro?'READ-ONLY':'READ-WRITE'}</span><div class="ms">${esc(m.dev)} · ${esc(m.fs)}${m.ov?' · Overlay':''}</div></div><button class="btn ${m.ro?'btn-a':'btn-g'}" data-a="mnt" data-mp="${esc(m.mp)}" data-rw="${m.ro?1:0}">${m.ro?'Make writable':m.ov?'Remove overlay':'Make read-only'}</button></div>`).join('');
}
function openMounts(){dlg('Partitions','<div id="mlist" style="max-height:58dvh;overflow:auto;color:var(--text)">Loading…</div>','Close');mlistLoad()}
async function mntAct(el){
  const mp=el.dataset.mp,rw=el.dataset.rw=='1';
  try{const j=await api.remount({mp,rw});toast(j.note||'Done',3200)}catch(e){toast(e.message,4200)}
  mlistLoad();
}

/* Batch Rename & APK names */
const PO=[['beginning','Beginning'],['end','End']];
const BOPS=[
 {g:'Text & name',id:'add',l:'Add word / string',h:'Insert text at the start, the end, or after the N-th word.',f:[{k:'word',l:'Text to add',t:'text'},{k:'sep',l:'Separator (blank = none)',t:'text',d:''},{k:'pos',l:'Position',t:'sel',d:'end',o:[['end','End'],['beginning','Beginning'],['nth','After N-th word']]},{k:'n',l:'After which word (N)',t:'num',d:1,show:['pos','nth']}]},
 {g:'Text & name',id:'remove_chars',l:'Remove characters (by count)',h:'Cut a fixed number of characters from the start or end of the name.',f:[{k:'num_chars',l:'How many characters',t:'num',d:1},{k:'pos',l:'Remove from',t:'sel',d:'beginning',o:PO}]},
 {g:'Text & name',id:'fixed_length',l:'Fixed filename length',h:'Truncate long names and pad short ones to the same length.',f:[{k:'target_length',l:'Target length',t:'num',d:20},{k:'padding_char',l:'Padding character',t:'text',d:'_'}]},
 {g:'Text & name',id:'remove_text',l:'Remove specific text',h:'Delete every occurrence of a string.',f:[{k:'text',l:'Text to remove',t:'text'},{k:'case_sensitive',l:'Case sensitive',t:'chk'}]},
 {g:'Text & name',id:'replace_text',l:'Replace specific text',h:'Find and replace inside names.',f:[{k:'old',l:'Find',t:'text'},{k:'new',l:'Replace with',t:'text'},{k:'case_sensitive',l:'Case sensitive',t:'chk'}]},
 {g:'Clean & format',id:'remove_emojis',l:'Remove emojis & symbols',h:'Strips emoji and other symbol characters from names.',f:[]},
 {g:'Clean & format',id:'remove_diacritics',l:'Remove Arabic diacritics (tashkeel)',h:'Removes harakat and tatweel from Arabic names.',f:[]},
 {g:'Numbering',id:'numeric_enum',l:'Numeric enumeration',h:'Add 001, 002… before or after each name (in name order).',f:[{k:'start',l:'Start at',t:'num',d:1},{k:'pad_width',l:'Total width',t:'num',d:3},{k:'pad_char',l:'Padding character',t:'text',d:'0'},{k:'sep',l:'Separator',t:'text',d:'_'},{k:'pos',l:'Position',t:'sel',d:'end',o:PO}]},
 {g:'Numbering',id:'alpha_enum',l:'Alphabetic enumeration',h:'Add A, B … Z, AA, AB… before or after each name.',f:[{k:'pad_width',l:'Total width',t:'num',d:1},{k:'pad_char',l:'Padding character (blank = none)',t:'text',d:''},{k:'sep',l:'Separator',t:'text',d:'_'},{k:'pos',l:'Position',t:'sel',d:'end',o:PO}]},
 {g:'Numbering',id:'unified_naming',l:'Unified numbered naming',h:'Rename everything to BaseName_001, BaseName_002…',f:[{k:'base',l:'Base name',t:'text'},{k:'sep',l:'Separator',t:'text',d:'_'},{k:'start',l:'Start at',t:'num',d:1},{k:'pad_width',l:'Total width',t:'num',d:3},{k:'pad_char',l:'Padding character',t:'text',d:'0'}]},
 {g:'Metadata & extensions',id:'append_size',l:'Append file size',h:'Adds the size, e.g. photo$2.4MB$ (files only).',f:[{k:'sep',l:'Wrapper character',t:'text',d:'$'}]},
 {g:'Metadata & extensions',id:'append_date',l:'Append modification date',h:'Adds the modified date, e.g. photo$2024-11-14$ (files only).',f:[{k:'sep',l:'Wrapper character',t:'text',d:'$'}]},
 {g:'Metadata & extensions',id:'change_ext',l:'Change file extension',h:'Files only.',f:[{k:'new_ext',l:'New extension',t:'text',ph:'md'}]},
 {g:'Metadata & extensions',id:'remove_ext',l:'Remove file extension',h:'Files only.',f:[]},
 {g:'Actions',id:'sort_ext',l:'Sort into folders by extension',h:'Moves every file into a folder named after its extension.',kind:'sort',danger:'Move the listed files into extension folders?',f:[]},
 {g:'Actions',id:'content',l:'Edit contents inside files',h:'Search, add, replace or delete text inside text files. Originals are backed up first.',kind:'content',f:[{k:'mode',l:'Operation',t:'sel',d:'search',o:[['search','Search for a string'],['add','Add a string'],['replace','Replace a string'],['delete','Delete a string']]},{k:'text',l:'Target string',t:'text'},{k:'replace',l:'Replacement string',t:'text',show:['mode','replace']},{k:'pos',l:'Add at',t:'sel',d:'append',o:[['append','End of file'],['prepend','Start of file']],show:['mode','add']}]},
 {g:'Actions',id:'apk',l:'APK smart rename',h:'Names each app file after its real app name, package and version.',kind:'apk',f:[{k:'style',l:'Separator style',t:'sel',d:'underscores',o:[['underscores','Underscores  Apex_Stream_Pro_v8.4.2.apk'],['spaces','Spaces  Apex Stream Pro v8.4.2.apk']]},{k:'format',l:'Name format',t:'sel',d:'1',o:[['1','AppName.apk'],['2','AppName_v1.2.3.apk'],['3','AppName_(com.pkg.name).apk'],['4','AppName_v1.2.3_(com.pkg).apk']]}]}
];
const B={items:[],scope:'folder',filter:'all',ext:'',op:BOPS[0],seq:0,tmr:0,busy:0,res:null,sel:[],trunc:0,carried:0};
const bslim=it=>({path:it.path,d:!!it.d,b:it.b||0,m:it.m||0});
const bopt=(arr,v)=>arr.map(([a,l])=>`<option value="${esc(a)}"${a==v?' selected':''}>${esc(l)}</option>`).join('');
const bRel=d=>d==bBase()?'':d.startsWith(bBase()+'/')?d.slice(bBase().length+1):d;
const bBase=()=>S.p;

function naturalKey(s){
  return String(s||'').split(/(\d+)/).map(t=>/^\d+$/.test(t)?Number(t):t.toLowerCase());
}
function stripDiacritics(s){
  return s.replace(/[\u064B-\u0657\u0670\u0640]/g,'');
}
function stripEmojis(s){
  return [...s].filter(ch=>{const cp=ch.codePointAt(0);return !(cp>=0x1F300&&cp<=0x1FAFF)||cp===0x200D}).join('');
}
function insertNthWord(text,ins,n){
  const parts=text.split(/([ _-]+)/);
  let cnt=0;
  for(let i=0;i<parts.length;i++){
    if(parts[i]&&!/^[ _-]+$/.test(parts[i])){
      cnt++;
      if(cnt==n){parts[i]=parts[i]+ins;return parts.join('')}
    }
  }
  return text+ins;
}
function alphaNum(index){
  let r='',n=index;
  while(n>=0){r=String.fromCharCode((n%26)+65)+r;n=Math.floor(n/26)-1}
  return r;
}
function calcNewName(name,isDir,sz,mt,op,p,idx){
  const dot=!isDir&&name.includes('.')&&!name.startsWith('.');
  let stem=dot?name.slice(0,name.lastIndexOf('.')):name;
  let ext=dot?name.slice(name.lastIndexOf('.')):'';
  const id=op.id;
  if(id=='add'){
    const w=String(p.word||''),sep=String(p.sep||''),pos=p.pos||'end',n=Math.max(1,+p.n||1);
    if(!w)throw new Error('Enter the text to add');
    if(pos=='beginning')stem=w+sep+stem;
    else if(pos=='end')stem=stem+sep+w;
    else stem=insertNthWord(stem,sep+w,n);
  }else if(id=='remove_chars'){
    const c=Math.max(1,+p.num_chars||1);
    stem=c>=stem.length?'file':(p.pos=='end'?stem.slice(0,-c):stem.slice(c));
  }else if(id=='fixed_length'){
    const len=Math.max(1,+p.target_length||20),pad=String(p.padding_char||'_')[0]||'_';
    stem=stem.length>len?stem.slice(0,len):stem+pad.repeat(len-stem.length);
  }else if(id=='remove_text'){
    const t=String(p.text||'');if(!t)throw new Error('Enter the text to remove');
    const re=new RegExp(t.replace(/[.*+?^${}()|[\]\\]/g,'\\$&'),p.case_sensitive?'g':'gi');
    stem=stem.replace(re,'').replace(/_+/g,'_').replace(/^_+|_+$/g,'')||'file';
  }else if(id=='replace_text'){
    const o=String(p.old||'');if(!o)throw new Error('Enter the text to find');
    const re=new RegExp(o.replace(/[.*+?^${}()|[\]\\]/g,'\\$&'),p.case_sensitive?'g':'gi');
    stem=stem.replace(re,String(p.new||''));
  }else if(id=='remove_emojis'){
    stem=stripEmojis(stem).replace(/_+/g,'_').replace(/^_+|_+$/g,'')||'file';
  }else if(id=='remove_diacritics'){
    stem=stripDiacritics(stem);
  }else if(id=='numeric_enum'){
    const st=+p.start||1,w=Math.max(1,+p.pad_width||1),ch=String(p.pad_char||'0')[0]||'0',sep=String(p.sep||'_');
    const num=String(idx+st).padStart(w,ch);
    stem=p.pos=='beginning'?(num+sep+stem):(stem+sep+num);
  }else if(id=='alpha_enum'){
    const w=Math.max(1,+p.pad_width||1),ch=String(p.pad_char||'')[0]||'',sep=String(p.sep||'_');
    let al=alphaNum(idx);if(ch)al=al.padStart(w,ch);
    stem=p.pos=='beginning'?(al+sep+stem):(stem+sep+al);
  }else if(id=='unified_naming'){
    const b=String(p.base||'');if(!b)throw new Error('Enter a base name');
    const st=+p.start||1,w=Math.max(1,+p.pad_width||1),ch=String(p.pad_char||'0')[0]||'0',sep=String(p.sep||'_');
    stem=`${b}${sep}${String(idx+st).padStart(w,ch)}`;
  }else if(id=='append_size'&&!isDir){
    const sep=String(p.sep||'$');stem=`${stem}${sep}${hs(sz)}${sep}`;
  }else if(id=='append_date'&&!isDir){
    const sep=String(p.sep||'$');const dt=new Date(mt*1000).toISOString().slice(0,10);
    stem=`${stem}${sep}${dt}${sep}`;
  }else if(id=='change_ext'&&!isDir){
    let ne=String(p.new_ext||'').trim();if(!ne.replace(/\./g,''))throw new Error('Enter the new extension');
    ext=ne.startsWith('.')?ne:'.'+ne;
  }else if(id=='remove_ext'&&!isDir){
    ext='';
  }
  return stem+ext;
}
function sanitizeName(s,spaces){
  let v=String(s||'').replace(/[\\/:*?"<>|\x00-\x1f]/g,'_');
  if(spaces)v=v.replace(/[ _]+/g,' ').trim().replace(/^\.+|\.+$/g,'');
  else v=v.replace(/[\s_]+/g,'_').replace(/^[_.\s]+|[_.\s]+$/g,'');
  return v.slice(0,200)||'unknown';
}
function apkName(info,p,ext){
  const sp=p.style=='spaces',sep=sp?' ':'_';
  const app=sanitizeName(info.app_name,sp);
  const ver=info.version_name?sanitizeName(info.version_name,sp):'';
  const pkg=sanitizeName(info.package,false);
  let stem=app;
  if(p.format=='2')stem=ver?`${app}${sep}v${ver}`:app;
  else if(p.format=='3')stem=`${app}${sep}(${pkg})`;
  else if(p.format=='4')stem=ver?`${app}${sep}v${ver}${sep}(${pkg})`:`${app}${sep}(${pkg})`;
  return stem+'.'+(ext||'apk');
}

function bFields(){
  const op=B.op;
  $('#bhint').textContent=op.h||'';
  $('#bpar').innerHTML=op.f.map(f=>{
    const id='bf_'+f.k,sh=f.show?` data-sk="${f.show[0]}" data-sv="${f.show[1]}"`:'';
    if(f.t=='chk')return`<label class="rec bfld"${sh}><input type="checkbox" id="${id}"${f.d?' checked':''}>${esc(f.l)}</label>`;
    const ctl=f.t=='sel'?`<select class="inp" id="${id}">${bopt(f.o,f.d)}</select>`:`<input class="inp" id="${id}" type="${f.t=='num'?'number':'text'}"${f.t=='num'?' inputmode="numeric" min="0"':''} value="${esc(f.d==null?'':f.d)}" placeholder="${esc(f.ph||'')}" autocomplete="off" autocapitalize="off" spellcheck="false">`;
    return`<div class="bfld"${sh}><div class="blab">${esc(f.l)}</div>${ctl}</div>`;
  }).join('');
  bVis();
}
function bVis(){$$('#bpar [data-sk]').forEach(e=>{const c=$('#bf_'+e.dataset.sk);e.style.display=c&&c.value==e.dataset.sv?'':'none'})}
function bParams(){
  const p={};B.op.f.forEach(f=>{const e=$('#bf_'+f.k);if(!e)return;p[f.k]=f.t=='chk'?e.checked:f.t=='num'?(e.value===''?'':+e.value):e.value});return p;
}
function bSeg(){
  $$('#bsc .seg-btn').forEach(b=>b.classList.toggle('active',b.dataset.v==B.scope));
  $$('#bfl .seg-btn').forEach(b=>b.classList.toggle('active',b.dataset.v==B.filter));
  $('#bext').style.display=B.filter=='ext'?'':'none';
  $('#bsel').disabled=!B.sel.length;$('#bsel').style.opacity=B.sel.length?'':'.4';
}
function bCount(){
  $('#btc').textContent=B.items.length?`${B.items.length} target${B.items.length>1?'s':''}${B.carried?' · carried over':''} in ${bBase()}`:'No matching items';
}
async function bTargets(){
  B.carried=0;B.trunc=0;
  if(B.scope=='sel'){B.items=B.sel.map(bslim);bCount();return bPreview(true)}
  const j=await api.batchTargets({base:bBase(),scope:B.scope,filter:B.filter,ext:$('#bext').value});
  B.items=j.items;bCount();bPreview(true);
}
function bSched(){clearTimeout(B.tmr);B.tmr=setTimeout(()=>bPreview(),220)}
function bStale(){B.res=null;$('#bpv').innerHTML='<div class="bnote">Adjust the options to see a preview.</div>';$('#bapply').disabled=true;$('#bsum').textContent=''}
function bShow(r){
  B.res=r;const rows=r.rows||[];let h='';
  if(r.kind=='content'){
    $('#bsum').textContent=r.mode=='search'?`${r.matches} match(es)`:`${r.changed} file(s) will change`;
    h=rows.map(x=>`<div class="brow"><div class="bo">${esc(x.old)}</div><div class="bn ${x.status=='modify'||x.status=='match'?'ok':'same'}">${esc(x.note||'')}</div><div class="bp">${esc(bRel(x.dir))}</div></div>`).join('');
    $('#bapply').disabled=r.mode=='search'||!r.changed;
  }else{
    $('#bsum').textContent=`${r.changed} will change · ${r.unchanged} unchanged`+(r.errors?` · ${r.errors} problem(s)`:'');
    h=rows.map(x=>`<div class="brow"><div class="bo">${esc(x.old)}</div><div class="bn ${x.err?'err':x.same?'same':'ok'}">${x.err?esc(x.err):'→ '+esc(x.new)}</div>${x.info?`<div class="bp">${esc(x.info)}</div>`:`<div class="bp">${esc(bRel(x.dir))}</div>`}</div>`).join('');
    $('#bapply').disabled=!r.changed;
  }
  $('#bpv').innerHTML=h||'<div class="bnote">Nothing to show for these options.</div>';
}
async function bPreview(){
  clearTimeout(B.tmr);
  if(!B.items.length){$('#bpv').innerHTML='<div class="bnote">No targets in current scope.</div>';$('#bapply').disabled=true;$('#bsum').textContent='';return}
  const p=bParams(),op=B.op,seq=++B.seq;
  const sorted=[...B.items].sort((a,b)=>dn(a.path).localeCompare(dn(b.path))||naturalKey(bn(a.path)).join('/').localeCompare(naturalKey(bn(b.path)).join('/')));
  try{
    if(op.id=='sort_ext'){
      const rows=sorted.filter(it=>!it.d).map(it=>{
        const name=bn(it.path),ext=(name.includes('.')?name.split('.').pop():'').toLowerCase()||'no_extension';
        return {path:it.path,old:name,new:ext+'/'+name,dest:jp(bBase(),ext),dir:dn(it.path),d:false,same:dn(it.path)==jp(bBase(),ext)};
      });
      return bShow({kind:'sort',rows,total:rows.length,changed:rows.filter(r=>!r.same).length,unchanged:rows.filter(r=>r.same).length,errors:0});
    }
    if(op.id=='content'){
      if(!p.text)throw new Error('Enter the target string');
      const files=sorted.filter(it=>!it.d);
      const j=await api.batchContent({paths:files.map(f=>f.path),mode:p.mode,text:p.text,replace:p.replace||'',pos:p.pos||'append',dry:true});
      if(seq!=B.seq)return;
      const by=new Map(j.files.map(f=>[f.path,f]));let matches=0,changed=0;
      const rows=files.map(it=>{
        const f=by.get(it.path)||{count:0},base={old:bn(it.path),dir:dn(it.path)};
        if(f.skipped)return {...base,status:'none',note:'skipped: '+f.skipped};
        matches+=f.count;if(f.changed)changed++;
        return p.mode=='search'?{...base,status:f.count?'match':'none',note:f.count?f.count+' match(es)':'no matches'}
          :{...base,status:f.changed?'modify':'none',note:f.changed?'will '+p.mode+(f.count>1?' ('+f.count+')':''):'no change'};
      });
      return bShow({kind:'content',mode:p.mode,rows,total:rows.length,changed,matches,skipped:0});
    }
    if(op.id=='apk'){
      const files=sorted.filter(it=>!it.d&&/\.(apk|apks|apkm|xapk|xpk)$/i.test(it.path));
      const j=files.length?await api.apkInfo(files.map(f=>f.path)):{info:{}};
      if(seq!=B.seq)return;
      const rows=files.map(it=>{
        const info=j.info[it.path],old=bn(it.path),dir=dn(it.path);
        if(!info||!info.package)return {path:it.path,dir,old,new:old,err:'No APK metadata'};
        return {path:it.path,dir,old,new:apkName(info,p,old.split('.').pop().toLowerCase()),info:`${info.package} v${info.version_name}`};
      });
      rows.forEach(r=>r.same=r.new==r.old);
      return bShow({kind:'apk',rows,total:rows.length,changed:rows.filter(r=>!r.err&&!r.same).length,unchanged:rows.filter(r=>!r.err&&r.same).length,errors:rows.filter(r=>r.err).length});
    }
    const rows=sorted.map((it,i)=>{
      const old=bn(it.path);
      try{
        const nw=calcNewName(old,it.d,it.b,it.m,op,p,i);
        return {path:it.path,dir:dn(it.path),d:it.d,old,new:nw,same:nw==old};
      }catch(e){
        return {path:it.path,dir:dn(it.path),d:it.d,old,new:old,same:true,err:e.message};
      }
    });
    return bShow({kind:'rename',rows,total:rows.length,changed:rows.filter(r=>!r.err&&!r.same).length,unchanged:rows.filter(r=>!r.err&&r.same).length,errors:rows.filter(r=>r.err).length});
  }catch(e){
    if(seq!=B.seq)return;
    B.res=null;$('#bpv').innerHTML=`<div class="bnote">${esc(e.message)}</div>`;$('#bapply').disabled=true;$('#bsum').textContent='';
  }
}
function bApply(){
  if(B.busy||!B.res)return;
  const op=B.op,r=B.res,p=bParams();
  const go=async()=>{
    B.busy=1;$('#bapply').disabled=true;bar(1);
    const errs=[];let done=0;const renames=[];
    try{
      if(op.id=='sort_ext'){
        const by={};r.rows.filter(x=>!x.same).forEach(x=>(by[x.dest]=by[x.dest]||[]).push(x));
        for(const dest of Object.keys(by)){
          try{await api.mkdir({dir:dn(dest),name:bn(dest)})}catch(e){if(!/already exists/i.test(e.message))throw e}
          const j=await api.transfer({paths:by[dest].map(x=>x.path),dest},true);
          done+=j.done||0;(j.failed||[]).forEach(f=>errs.push(f.error));
          const bad=new Set((j.failed||[]).map(f=>f.path));
          by[dest].forEach(x=>{if(!bad.has(x.path))renames.push({old:x.path,new:jp(dest,bn(x.path))})});
        }
      }else if(op.id=='content'){
        const j=await api.batchContent({paths:B.items.filter(it=>!it.d).map(it=>it.path),mode:p.mode,text:p.text,replace:p.replace||'',pos:p.pos||'append',dry:false});
        done=j.changed;j.files.forEach(f=>{if(f.skipped)errs.push(bn(f.path)+': '+f.skipped)});
      }else{
        /* Collision safe: names that other items in this batch are about to take are freed first through temporary names. */
        const rows=r.rows.filter(x=>!x.err&&!x.same);
        const moving=new Set(rows.map(x=>x.dir+'/'+x.old)),staged=[],direct=[];
        rows.forEach((x,i)=>(moving.has(x.dir+'/'+x.new)?staged:direct).push([x,i]));
        for(const [x,i] of staged){
          try{const t='.fvtmp_'+Math.random().toString(36).slice(2,8)+'_'+i;const mv=await api.rename({path:x.path,new_name:t});x.tmp=mv.path}
          catch(e){errs.push(x.old+': '+e.message)}
        }
        for(const [x] of direct){
          try{const mv=await api.rename({path:x.path,new_name:x.new});renames.push({old:x.path,new:mv.path});done++}
          catch(e){errs.push(x.old+': '+e.message)}
        }
        for(const [x] of staged){
          if(!x.tmp)continue;
          try{const mv=await api.rename({path:x.tmp,new_name:x.new});renames.push({old:x.path,new:mv.path});done++}
          catch(e){errs.push(x.old+': '+e.message);try{await api.rename({path:x.tmp,new_name:x.old})}catch(_){}}
        }
      }
      const map=new Map(renames.map(x=>[x.old,x.new]));
      B.items=B.items.map(it=>map.has(it.path)?{...it,path:map.get(it.path),n:bn(map.get(it.path))}:it);
      B.carried=1;bCount();
      const msg=`✅ ${done} done`+(errs.length?` · ${errs.length} failed: ${errs[0]}`:'');
      $('#bpv').innerHTML=`<div class="bnote${errs.length?'':' good'}">${esc(msg)}</div>`;
      $('#bsum').textContent='';B.res={done};toast(msg,errs.length?6000:3200);
    }catch(e){toast(e.message,5200);$('#bapply').disabled=false}
    finally{B.busy=0;bar(0)}
    reload();loadInfo();
  };
  const ask=op.id=='content'?`Modify text in ${r.changed} file(s)? The originals are backed up first.`:op.danger;
  ask?dlg('Confirm',esc(ask),'Apply',go,1):go();
}
function brn(){
  B.sel=selItems().map(bslim);B.scope=B.sel.length?'sel':'folder';B.filter='all';B.carried=0;B.res=null;
  if(!$('#bop').options.length){
    const gs=[...new Set(BOPS.map(o=>o.g))];
    $('#bop').innerHTML=gs.map(g=>`<optgroup label="${esc(g)}">${BOPS.filter(o=>o.g==g).map(o=>`<option value="${o.id}">${esc(o.l)}</option>`).join('')}</optgroup>`).join('');
  }
  $('#bext').value='';$('#bop').value=B.op.id;bFields();bSeg();
  $('#bpath').textContent=bBase();$('#bp').classList.add('on');syncPanels();
  bTargets();
}
const bclose=()=>{if(!B.busy){$('#bp').classList.remove('on');clearTimeout(B.tmr);syncPanels()}};
$('#bop').addEventListener('change',e=>{B.op=BOPS.find(o=>o.id==e.target.value);bFields();bPreview()});
$('#bpar').addEventListener('input',()=>{bVis();bSched()});
$('#bpar').addEventListener('change',()=>{bVis();bSched()});
$('#bext').addEventListener('input',()=>{clearTimeout(B.tmr);B.tmr=setTimeout(bTargets,300)});

/* ---------- Settings & Themes ---------- */
const SW=[null,'#58A6FF','#BC8CFF','#F0883E','#F778BA','#F85149','#E3B341','#39C5CF'];
const SEG3=[['small','Small'],['normal','Normal'],['large','Large']];
const ST=[['Navigation & Home'],
['sel','nav','Navigation',[['drawer','Side drawer'],['dock','Bottom dock']],'Switches at once. The dock replaces the drawer'],
['sel','home','Home Screen',[['files','Files'],['photos','Photos'],['audio','Audio'],['apk','APKs']],'The screen Studio opens first. Default: Files'],
['tgl','pageMode','Full-Page Views','Open Settings, History, Tools & Batch Rename as normal pages instead of slide-over popups'],
['Top Bar Buttons'],
['tgl','btnMenu','Show Menu Button','Top-left sidebar menu button'],
['tgl','btnHist','Show History Button','Quick clock icon in the top bar'],
['tgl','btnSort','Show View & Sort Button','Sliders icon for grid/list and sorting'],
['tgl','btnSearch','Show Search Button','Magnifying glass search button'],
['tgl','btnTheme','Show Day / Night Button','Sun/moon theme switch button'],
['tgl','btnMore','Show More Options Button','3-dot options button in the top bar'],
['tgl','showTabBar','Show Tab Bar','Display folder tabs above the header'],
['tgl','showBc','Show Path Bar','Display the clickable breadcrumb bar'],
['More Options Menu'],
['sel','ddMode','Menu Box Size',[['small','Small'],['custom','Custom'],['full','Full']],'Shrink the 3-dot dropdown into a scrollable compact box'],
['ddsz'],
['tgl','autoCloseMenu','Close Menu on Scroll','Automatically hide dropdown menus when scrolling files'],
['Appearance'],
['sel','theme','Night Mode',[['system','System'],['dark','Dark'],['light','Light']]],
['tgl','black','Pure Black Mode','AMOLED-friendly darkness'],
['gl'],['rng','gint','Glass Intensity','Blur strength for every glass style'],
['tgl','live','Immersive Background','Animated gradient orbs'],
['rng','orb','Background Glow','How bright the blurred color orbs are'],
['tgl','sc','Smart Contrast','Keeps text and icons readable on glass'],
['acc'],['sel','fs','Font Size',SEG3],['sel','is','Icon Size',SEG3],
['sel','an','Animations',[['off','Off'],['normal','Normal'],['fast','Fast']]],
['sel','bar','Header and Toolbar Position',[['top','Top'],['bottom','Bottom']],'Top is used while the Bottom dock is on'],
['th'],['sel','lay','Layout',[['a','A Toolbar'],['b','B Pill'],['c','C Floating']],'Independent of theme, mode and corners'],['cr'],['Buttons & FAB'],['sel','fp','FAB Position',[['right','Right'],['left','Left'],['center','Center']],'Long-press the button and drag it anywhere'],['sel','fz','FAB Size',[['small','Small'],['normal','Normal'],['large','Large']]],['fr'],
['Performance'],['sel','perf','Performance Mode',[['low','Low CPU'],['normal','Balanced'],['high','High Res']]],
['File Browser'],
['sel','view','Default View',[['grid','Grid'],['list','List']]],
['sel','sort','Default Sort',[['name','Name'],['date','Date'],['size','Size'],['type','Type']]],
['tgl','thumbs','Show Thumbnails','Preview images in the file list'],
['tgl','appic','App Icons','Show the real icon of APK files and app folders'],
['tgl','hid','Show Hidden Files','Files starting with a dot'],
['tgl','compact','Compact Mode','Smaller items, less padding'],
['tgl','ptr','Pull to Refresh','Drag down from the top of the file list or history to refresh'],
['tgl','showSizeGrid','Show Size in Grid','Display file size instead of octal permissions under grid items'],
['tgl','confirmDel','Confirm Before Delete','Ask for confirmation before permanently deleting items'],
['tgl','vibrate','Haptic Feedback','Light vibration on long-press and pull-to-refresh'],
['tgl','selkeep','Keep Selection Per Page','Remember selection per tab and folder'],
['sel','opt','Item Options',[['dots','3-dot button'],['hold','Long press']]],
['lnk','def','Default Folder'],['sel','ntb','New Tab Behavior',[['default','Default Path'],['ask','Ask Every Time']]],
['Media & Viewer'],
['tgl','auto','Auto-play Media','Start audio and video as soon as the viewer opens'],
['tgl','wrap','Text Wrap','Wrap long lines in the editor'],
['tgl','htmlDevBar','HTML Viewport Buttons','Show Phone / Tablet / Desktop buttons when previewing HTML pages'],
['Device Control'],['act','dv_users','Users Manager'],['act','dv_apps','Apps & Services'],['act','dv_sys','System & Device Info'],['sel','appLabel','App List Labels',[['name','App Name'],['pkg','Package'],['both','Both']],'How apps are displayed inside Apps & Services'],['History'],['act','hopen','Open History Page'],['act','hclr','Clear Saved History'],['User'],['lnk','name','Display Name'],
['System'],
['tgl','keepperm','Keep owner & permissions on copy/move','Copy and move keep the original owner and mode'],
['tgl','securedel','Secure delete outside /sdcard','Overwrite files with random data before deleting them'],
['tgl','automount','Auto-mount system partitions','Remount system partitions read-write automatically before a change'],
['tgl','ovl','Overlay fallback','Use a writable overlay when a partition cannot be remounted (EROFS)'],
['act','mounts','Partitions'],
['act','cache','Clear Thumbnail Cache'],
['act','reset','Reset all settings']];

function rs(){
  const p=S.pf;
  const lt=document.documentElement.dataset.theme=='light',pz=p.perf=='low'?'Paused while Low CPU mode is on':p.black&&!lt?'Paused while Pure Black is on':'';
  $('#spc').innerHTML=ST.filter(r=>!(r[1]=='black'&&lt)&&!(r[1]=='orb'&&(!p.live||pz))).map(r=>{const[t,k,l,o]=r;
    if(t=='tgl')return`<div class="s-item" data-a="tgl" data-k="${k}"><div><div class="s-itl">${l}</div><div class="s-isub">${k=='live'&&pz?pz:o}</div></div><div class="toggle${p[k]?' on':''}"${k=='live'&&pz?' style="opacity:.5"':''}></div></div>`;
    if(t=='sel')return`<div class="s-item col"><div><div class="s-itl">${l}</div>${r[4]?`<div class="s-isub">${r[4]}</div>`:''}</div><div class="seg-row">${o.map(([v,n])=>`<button class="seg-btn${p[k]==v?' active':''}" data-a="seg" data-k="${k}" data-v="${v}">${n}</button>`).join('')}</div></div>`;
    if(t=='gl')return`<div class="s-item col"><div><div class="s-itl">Glass Style</div><div class="s-isub">${p.perf=='low'?'Paused while Low CPU mode is on':'Tap a card to preview it live'}</div></div><div class="gl">${[['off','Off'],['blur','Blur'],['frost','Frost'],['liquid','Liquid'],['aero','Aero']].map(([v,n])=>`<button class="gc${p.glass==v?' on':''}" data-a="seg" data-k="glass" data-v="${v}"><div class="gp"><div class="gi ${v=='off'?'off':'gs-'+v}"></div></div>${n}</button>`).join('')}</div></div>`;
    if(t=='rng')return`<div class="s-item col"><div class="s-itl">${l}</div><input class="rng" type="range" min="0" max="100" value="${p[k]}" oninput="S.pf.${k}=+this.value;save();ap()"><div class="s-isub">${o}</div></div>`;
    if(t=='acc')return`<div class="s-item col"><div class="s-itl">Accent Color</div><div class="sw">${SW.map(c=>`<i data-a="acc" data-v="${c||''}" class="${p.accent==c?'on':''}" style="background:${c||'#3FB950'}"></i>`).join('')}<input type="color" value="${p.accent||'#3FB950'}" oninput="S.pf.accent=this.value;save();ap()"></div></div>`;
    if(t=='lnk')return`<div class="s-item" data-a="lnk" data-k="${k}"><div><div class="s-itl">${l}</div><div class="s-isub">${p[k]}</div></div><i class="fa-solid fa-chevron-right" style="color:var(--text2);font-size:.75rem"></i></div>`;
    if(t=='act')return`<div class="s-item" data-a="act" data-k="${k}"><div><div class="s-itl"${k=='reset'||k=='hclr'?' style="color:var(--danger)"':''}>${l}</div><div class="s-isub">${k=='reset'?'Restore the default look and behavior (your files are not touched)':k=='mounts'?'Inspect or change the real mount states':k=='dv_users'?'Create, start, stop, switch and inspect device users':k=='dv_apps'?'Manage installed apps, permissions, exports and package tool':k=='dv_sys'?'Live CPU, RAM, network, partitions, diagnostics and logs':k=='hopen'?'View, filter, and manage saved history':k=='hclr'?'Removes all saved history from the server':'Delete cached thumbnails'}</div></div><i class="fa-solid ${k=='reset'?'fa-rotate-left':k=='mounts'?'fa-hdd':k=='dv_users'?'fa-users':k=='dv_apps'?'fa-border-all':k=='dv_sys'?'fa-microchip':k=='hopen'?'fa-clock-rotate-left':k=='hclr'?'fa-trash-can':'fa-trash'}" style="color:${k=='mounts'||k=='hopen'?'var(--text2)':'var(--danger)'};font-size:.75rem"></i></div>`;
    if(t=='th'){const dk=document.documentElement.dataset.theme=='dark';return`<div class="s-item col"><div><div class="s-itl">Theme</div><div class="s-isub">17 styles, each in light and dark. <i class="fa-solid fa-bolt"></i> = heavy effects. Tap to preview live.</div></div><div class="thg">${[['0','FileVault','161B22','3FB950','F0F2F5','1A7F37'],...TH.map((x,i)=>[''+(i+1),x[0]+(HV.has(i+1)?' <i class="fa-solid fa-bolt"></i>':''),x[3],x[4],x[5],x[6]])].map(([v,n,db,da,lb,la])=>`<button class="thc${p.th==v?' on':''}" data-a="seg" data-k="th" data-v="${v}" style="background:#${dk?db:lb};color:${dk?'#eee':'#111'};--c:#${dk?da:la}"><i style="background:#${dk?da:la}"></i>${n}</button>`).join('')}</div></div>`}
    if(t=='cr')return`<div class="s-item col"><div><div class="s-itl">Chrome Corners</div><div class="s-isub">Tabs, header and path bar share one radius</div></div><div class="seg-row">${[['def','Theme'],['0','Sharp'],['8','Soft'],['16','Round'],['28','Pill']].map(([v,n])=>`<button class="seg-btn${p.cr==v?' active':''}" data-a="seg" data-k="cr" data-v="${v}">${n}</button>`).join('')}</div><input class="rng" type="range" min="0" max="32" value="${p.crv}" oninput="S.pf.cr='x';S.pf.crv=+this.value;save();ap()"><div class="s-itl">Content Corners</div><div class="seg-row">${[['def','Theme'],['0','0'],['8','8'],['16','16'],['24','24']].map(([v,n])=>`<button class="seg-btn${p.ccr==v?' active':''}" data-a="seg" data-k="ccr" data-v="${v}">${n}</button>`).join('')}</div>${LK(p)}</div>`;
    if(t=='ddsz')return p.ddMode=='custom'?`<div class="s-item col"><div class="s-itl">Custom Menu Max Height (${p.ddMaxH}px)</div><input class="rng" type="range" min="120" max="600" step="10" value="${p.ddMaxH}" oninput="S.pf.ddMaxH=+this.value;save();ap();this.previousElementSibling.textContent='Custom Menu Max Height ('+this.value+'px)'"><div class="s-itl" style="margin-top:6px">Custom Menu Width (${p.ddW}px)</div><input class="rng" type="range" min="140" max="340" step="5" value="${p.ddW}" oninput="S.pf.ddW=+this.value;save();ap();this.previousElementSibling.textContent='Custom Menu Width ('+this.value+'px)'"></div>`:'';
    if(t=='fr')return`<div class="s-item" data-a="fabr"><div><div class="s-itl">Reset FAB Position</div><div class="s-isub">Put the + button back in its corner</div></div><i class="fa-solid fa-rotate-left" style="color:var(--text2);font-size:.75rem"></i></div>`;
    return`<div class="s-sec">${t}</div>`}).join('');
  $('#un').textContent=p.name;
}

const lum=c=>{const[r,g,b]=c.map(v=>(v/=255)<=.04045?v/12.92:((v+.055)/1.055)**2.4);return .2126*r+.7152*g+.0722*b};
const cr=(a,b)=>{const x=lum(a),y=lum(b);return(Math.max(x,y)+.05)/(Math.min(x,y)+.05)};
const mx=(a,b,t)=>a.map((v,i)=>v+(b[i]-v)*t);
const hx=h=>{h=(h||'').trim().replace('#','');if(h.length==3)h=[...h].map(c=>c+c).join('');const n=parseInt(h,16)||0;return[n>>16,n>>8&255,n&255]};
const fit=(c,Z,m)=>{const d=lum(Z)>.18?[0,0,0]:[255,255,255];for(let t=0;t<=1;t+=.04){const x=mx(c,d,t);if(cr(x,Z)>=m)return x}return d};
const GT={blur:{d:[22,27,34,.65,1],l:[255,255,255,.65,1]},frost:{d:[255,255,255,.1,1.08],l:[255,255,255,.55,1.08]},liquid:{d:[255,255,255,.14,1.1],l:[255,255,255,.5,1.1]},aero:{d:[70,120,190,.5,1],l:[130,182,242,.6,1]}};
const TK=['folder','danger','blue','purple','green','orange','teal'];
function sc(){
  const b=document.body,r=document.documentElement,p=S.pf,fc=$('#fc'),gl=b.classList.contains('gs'),ob=b.classList.contains('orb'),sg=p.sc&&gl,sf=p.sc&&(gl||ob),ks=['text','text2','acc','on',...TK],tn=k=>k=='acc'?'--accent':k=='on'?'--onacc':'--'+k;
  b.classList.toggle('gsc',!!sg);
  if(!sg){b.style.removeProperty('--gk');ks.forEach(k=>b.style.removeProperty('--g-'+k))}
  if(!sf){ks.forEach(k=>fc.style.removeProperty(tn(k)));return}
  const cs=getComputedStyle(b),v=k=>hx(cs.getPropertyValue(k)),dk=r.dataset.theme=='dark',oo=ob?parseFloat(cs.getPropertyValue('--oo'))||0:0,
    w=a=>a.sort((x,y)=>dk?lum(y)-lum(x):lum(x)-lum(y))[0],
    C=mx(v('--bg'),w([v('--accent'),v('--blue'),v('--purple')]),oo),T=v('--text'),
    rgb=c=>'rgb('+c.map(Math.round)+')',
    fill=(Z,set)=>{set('text',fit(T,Z,7));set('text2',fit(v('--text2'),Z,4.5));const ac=fit(v('--accent'),Z,4.5);set('acc',ac);set('on',lum(ac)>.3?[8,19,11]:[255,255,255]);TK.forEach(k=>set(k,fit(v('--'+k),Z,3.2)))};
  fill(C,(k,c)=>fc.style.setProperty(tn(k),rgb(c)));
  if(!sg)return;
  const[tr,tg,tb,ta,br]=GT[p.glass][dk?'d':'l'],B=mx(C,w(TK.map(k=>v('--'+k))),.25).map(c=>Math.min(255,c*br)),S0=mx(B,[tr,tg,tb],ta),sk=cs.getPropertyValue('--gt').split(',').map(Number);
  let a=0;while(a<.59&&cr(T,mx(S0,sk,a))<7)a+=.05;
  b.style.setProperty('--gk',a.toFixed(2));
  fill(mx(S0,sk,a),(k,c)=>b.style.setProperty('--g-'+k,rgb(c)));
}

function syncPanels(){
  const any=!!document.querySelector('.panel.on');
  document.body.classList.toggle('has-panel',any);
  if(any)closeDD();
}

function ap0(){
  const p=S.pf,r=document.documentElement,b=document.body,dk=p.theme=='dark'||p.theme=='system'&&matchMedia('(prefers-color-scheme:dark)').matches;
  const pt=r.dataset.theme;r.dataset.theme=dk?'dark':'light';if(pt&&pt!=r.dataset.theme){r.classList.add('tt');setTimeout(()=>r.classList.remove('tt'),450)}
  const ac=p.accent||(dk?'#3FB950':'#1A7F37'),q=parseInt(ac.slice(1),16);r.style.setProperty('--onacc',(.299*(q>>16)+.587*(q>>8&255)+.114*(q&255))/255>.6?'#08130b':'#fff');
  const tb=$('#thb i');if(tb)tb.className='fa-solid '+(dk?'fa-sun':'fa-moon');
  const low=p.perf=='low',hi=p.perf=='high',g=low?'off':p.glass;
  ['blur','frost','liquid','aero'].forEach(x=>b.classList.toggle('gs-'+x,g==x));b.classList.toggle('gs',g!='off');
  b.classList.toggle('lowcpu',low);b.classList.toggle('hires',hi);r.style.setProperty('--gb',(8+p.gint*.32)*(hi?1.25:1)+'px');
  if(p.accent){const n=parseInt(p.accent.slice(1),16);r.style.setProperty('--accent',p.accent);r.style.setProperty('--dim',`rgba(${n>>16},${n>>8&255},${n&255},.15)`)}else{r.style.removeProperty('--accent');r.style.removeProperty('--dim')}
  b.classList.toggle('hold',p.opt=='hold');b.classList.toggle('black',!!p.black);b.classList.toggle('compact',!!p.compact);
  b.classList.toggle('anim-off',p.an=='off');b.classList.toggle('anim-fast',p.an=='fast');
  r.style.fontSize={small:'14px',normal:'16px',large:'18px'}[p.fs];
  r.style.setProperty('--ic',{small:46,normal:58,large:70}[p.is]*(p.compact?.82:1)*(hi?1.08:1)+'px');
  const ob=!low&&!!p.live&&!(p.black&&dk);$('#lbg').classList.toggle('on',ob);b.classList.toggle('orb',ob);r.style.setProperty('--oo',(.03+p.orb*.0045).toFixed(3));sc();const dkm=p.nav=='dock';b.classList.toggle('dock',dkm);b.classList.toggle('bot',p.bar=='bottom'&&!dkm);if(dkm)side(0);const hbMap={btnMenu:'#hb-menu',btnHist:'#hb-hist',btnSort:'#hb-sort',btnSearch:'#hb-search',btnTheme:'#thb',btnMore:'#hb-more'};
Object.entries(hbMap).forEach(([k,sel])=>{const el=$(sel);if(el)el.style.display=p[k]===0?'none':''});
b.classList.toggle('no-tabs',!p.showTabBar);
b.classList.toggle('no-bc',!p.showBc);
b.classList.toggle('pages',p.pageMode!==0);
b.classList.remove('dd-small','dd-custom','dd-full');
const dm=p.ddMode||'small';b.classList.add('dd-'+dm);
if(dm=='small'){r.style.setProperty('--dd-max-h','220px');r.style.setProperty('--dd-w','185px')}
else if(dm=='custom'){r.style.setProperty('--dd-max-h',Math.max(120,Math.min(600,+p.ddMaxH||220))+'px');r.style.setProperty('--dd-w',Math.max(140,Math.min(340,+p.ddW||195))+'px')}
else{r.style.setProperty('--dd-max-h','calc(100dvh - 80px)');r.style.setProperty('--dd-w','210px')}
syncPanels();
barPos();dockUI();
}
function barPos(){const on=document.body.classList.contains('bot');document.documentElement.style.setProperty('--bo',on?['.tab-bar','.header','.bc'].reduce((a,q)=>a+($(q)?.offsetHeight||0),0)+'px':'0px')}
addEventListener('resize',barPos);
function setp(k,v){
  S.pf[k]=v;if(k=='view')S.view=v;if(k=='sort')S.sort=v;if(k=='fp'){S.pf.fx=S.pf.fy=null}if(k=='th'){const t=TH[+v-1];if(t){S.pf.glass=t[2]||'off';S.pf.live=t[7]?1:0}}
  save();ap();rs();if(S.items.length)render();
}
matchMedia('(prefers-color-scheme:dark)').addEventListener?.('change',()=>{ap();rs()});
function fopts(it,el){S.ci=it;const f=S.fav.has(it.path);menu(di('open','fa-folder-open','Open')+(it.d?'':di('dl1','fa-download','Download'))+di('ren','fa-pen','Rename')+di('dup','fa-clone','Duplicate')+(TL[it.t]?di('conv','fa-right-left','Convert'):'')+di('fav','fa-star',f?'Remove star':'Add star')+di('cp','fa-copy','Copy')+di('cut','fa-scissors','Cut')+di('sel1','fa-square-check','Select')+sep+di('info','fa-circle-info','Properties')+di('perm','fa-shield-halved','Permissions')+di('del','fa-trash','Delete','','" style="color:var(--danger)'),el)}

async function _saveBlob(blob,name){
  const u=URL.createObjectURL(blob);
  const l=document.createElement('a');
  l.href=u;l.download=name||'download';l.style.display='none';
  document.body.appendChild(l);l.click();l.remove();
  setTimeout(()=>{try{URL.revokeObjectURL(u)}catch(_){}},10000);
}
async function _fetchFileBlob(path,fileName){
  const isJsonFile=/\.json$/i.test(fileName||'');
  const urls=[
    '/api/dl?path='+enc(path),
    '/api/serve?path='+enc(path),
    '/api/download?path='+enc(path)
  ];
  let lastErr=null;
  for(const u of urls){
    try{
      const r=await fetch(u,{credentials:'same-origin'});
      if(r.status==401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
      if(!r.ok){lastErr=new Error('HTTP '+r.status);continue}
      const ct=(r.headers.get('content-type')||'').toLowerCase();
      const blob=await r.blob();
      if(!isJsonFile&&ct.includes('application/json')&&blob.size<4096){
        const txt=await blob.text();
        try{
          const j=JSON.parse(txt);
          if(j&&(j.error||j.ok===false||j.detail)){
            lastErr=new Error(j.error||j.detail||'Download failed');
            continue;
          }
        }catch(_){}
      }
      return blob;
    }catch(e){
      lastErr=e;
      if(e&&/Session expired/i.test(e.message))throw e;
    }
  }
  // Fallback for text/code files via /api/read
  try{
    const jr=await api.read(path);
    if(jr&&typeof jr.content==='string'){
      return new Blob([jr.content],{type:'text/plain;charset=utf-8'});
    }
  }catch(_){}
  throw lastErr||new Error('Download failed');
}
function _triggerDirectDownload(url,name){
  const l=document.createElement('a');
  l.href=url;
  if(name)l.download=name;
  l.rel='noopener';
  l.style.display='none';
  document.body.appendChild(l);
  l.click();
  l.remove();
}
function dl(a){
  if(!a||!a.length)return;
  const files=a.filter(x=>!x.d);
  const dirs=a.filter(x=>!!x.d);

  // Files only (single OR multiple): download as separate individual files, staggered so browser doesn't block them
  if(!dirs.length){
    if(files.length===1){
      const it=files[0];
      toast('Downloading '+it.n,1600);
      _triggerDirectDownload('/api/dl?path='+enc(it.path),it.n||'');
      logHistory(it.path,it.n,false,'downloaded',it.b||0);
      return;
    }
    toast('Downloading '+files.length+' files...',2200);
    files.forEach((it,i)=>{
      logHistory(it.path,it.n,false,'downloaded',it.b||0);
      setTimeout(()=>{
        _triggerDirectDownload('/api/dl?path='+enc(it.path),it.n||'');
      },i*350);
    });
    return;
  }

  // Folders (or mixed selection containing folder(s)): stream each folder as .tar, and download loose files separately
  files.forEach((it,i)=>{
    logHistory(it.path,it.n,false,'downloaded',it.b||0);
    setTimeout(()=>{
      _triggerDirectDownload('/api/dl?path='+enc(it.path),it.n||'');
    },i*350);
  });

  dirs.forEach((dir,idx)=>{
    logHistory(dir.path,dir.n,true,'downloaded',dir.b||0);
    const delay=(files.length*350)+(idx*400);
    setTimeout(()=>{
      api.call('POST','/api/dlprep',{paths:[dir.path]}).then(j=>{
        const name=j.name||(dir.n+'.tar');
        toast('Downloading '+name,2200);
        _triggerDirectDownload('/api/dltar?t='+enc(j.t),name);
      }).catch(e=>toast('Download failed: '+(e&&e.message||e),4200));
    },delay);
  });
}

/* ---------- Viewer & Editor ---------- */
const V={it:null,list:[],i:0,dirty:0,orig:'',crlf:0,enc:'utf-8',ta:null,prev:0,url:''};
const isHtml=it=>/\.html?$/i.test(it.n);
const fmtDur=s=>{s=Math.round(s);const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return(h?h+':'+String(m).padStart(2,'0'):m)+':'+String(x).padStart(2,'0')};
function openItem(it){
  if(it.afs){toast('Opening '+it.n+' · reading partition tables…',1100);return nav(it.path)}
  if(it.isArch){if(it.d)return nav(it.path);if(window.AnToolOpenSpecial)return window.AnToolOpenSpecial(it);return;}
  if(it.d)return nav(it.path);
  const t=it.t;
  if(t=='image'||t=='video'||t=='audio'||t=='pdf'){logHistory(it.path,it.n,false,'opened',it.b||0);return viewMedia(it)}
  if(t=='doc'||t=='code'||t=='file'){logHistory(it.path,it.n,false,'opened',it.b||0);return viewText(it)}
  if(window.AnToolOpenSpecial && window.AnToolOpenSpecial(it)) return;
  dlg('File Options',`<div class="s-isub" style="margin-bottom:10px">${esc(it.n)} (${esc(it.s||hs(it.b||0))})</div><div class="m-body">Open as text or download this file?</div>`,'Download',()=>dl([it]));
}
function showVW(it){V.it=it;V.prev=0;V.url='';if(V.blob){try{URL.revokeObjectURL(V.blob)}catch(_){}V.blob=''}$('#vwt').textContent=it.n;const _vw=$('#vw');_vw.classList.remove('vw-min','vw-drag');_vw.style.left=_vw.style.top=_vw.style.right=_vw.style.bottom='';_vw.classList.add('on');$('#vsave').style.display='none';['#vweb','#vrel','#vopen','#vtab','#vmin','#vfull'].forEach(i=>{const e=$(i);if(e)e.style.display='none'});const vf=$('#vfull i');if(vf)vf.className='fa-solid fa-expand';const vm=$('#vmin i');if(vm)vm.className='fa-solid fa-window-minimize';$('#vdirty').textContent='';$('#vprev').style.display=$('#vnext').style.display='none'}
function closeVW(force){
  if(V.dirty&&!force){dlg('Unsaved changes','Discard edits to '+esc(V.it.n)+'?','Discard',()=>closeVW(1),1);return}
  if(document.fullscreenElement)document.exitFullscreen?.().catch(()=>{});
  const m=$('#vwb video,#vwb audio');if(m){try{m.pause();m.removeAttribute('src');m.load()}catch(_){}}
  if(V.blob){try{URL.revokeObjectURL(V.blob)}catch(_){}V.blob=''}
  const _vw=$('#vw');_vw.classList.remove('on','vw-min','vw-drag');_vw.style.left=_vw.style.top=_vw.style.right=_vw.style.bottom='';$('#vwb').innerHTML='';V.it=null;V.dirty=0;V.ta=null;
}
function viewMedia(it){V.list=S.v.filter(x=>!x.d&&x.t==it.t);V.i=Math.max(0,V.list.findIndex(x=>x.path==it.path));showMedia(it)}
function showMedia(it){
  showVW(it);V.ta=null;
  const serveUrl='/api/serve?path='+enc(it.path);
  const dlInline='/api/dl?inline=1&path='+enc(it.path);
  V.url=serveUrl;
  const b=$('#vwb');
  ['#vtab','#vmin','#vfull'].forEach(i=>{const e=$(i);if(e)e.style.display=''});
  const fail=()=>{if(V.it&&V.it.path==it.path)b.innerHTML=`<div class="errbox"><i class="fa-solid fa-triangle-exclamation fa-3x"></i><p>This browser cannot display ${esc(it.n)}</p><div class="m-acts" style="justify-content:center;flex-wrap:wrap"><button class="btn btn-g" data-a="vtab">Open in tab</button><button class="btn btn-a" data-a="vdl">Download</button></div></div>`};
  if(it.t=='image'){
    let triedFallback=false;
    b.innerHTML=`<img class="vimg" alt="${esc(it.n)}" src="${serveUrl}">`;
    const im=b.querySelector('img');
    im.onerror=()=>{if(!triedFallback){triedFallback=true;V.url=dlInline;im.src=dlInline;return}fail()};
    im.onload=()=>{if(V.it&&V.it.path==it.path)$('#vwt').textContent=it.n+' · '+im.naturalWidth+'×'+im.naturalHeight+' · '+it.s};
  }else if(it.t=='pdf'){
    b.innerHTML=`<iframe src="${serveUrl}" style="width:100%;height:100%;border:0;background:#fff"></iframe>`;
    fetch(serveUrl,{credentials:'same-origin'}).then(r=>{if(!r.ok)throw new Error('serve');return null}).catch(()=>{
      if(!V.it||V.it.path!=it.path)return;
      V.url=dlInline;
      b.innerHTML=`<iframe src="${dlInline}" style="width:100%;height:100%;border:0;background:#fff"></iframe>`;
    });
  }else{
    const el=document.createElement(it.t=='video'?'video':'audio');
    el.controls=true;el.playsInline=true;el.preload='metadata';el.src=serveUrl;
    if(S.pf.auto)el.autoplay=true;
    if(it.t=='video'){el.style.maxWidth='100%';el.style.maxHeight='100%'}
    else{el.style.width='90%';el.style.maxWidth='540px'}
    let triedFallback=false;
    el.addEventListener('loadedmetadata',()=>{const d=el.duration;if(V.it&&V.it.path==it.path&&isFinite(d))$('#vwt').textContent=it.n+' · '+fmtDur(d)+(it.t=='video'&&el.videoWidth?' · '+el.videoWidth+'×'+el.videoHeight:'')});
    el.addEventListener('error',()=>{
      if(!triedFallback){
        triedFallback=true;V.url=dlInline;el.src=dlInline;el.load();
        if(S.pf.auto)el.play().catch(()=>{});
        return;
      }
      fail();
    });
    b.innerHTML='';b.appendChild(el);
    if(S.pf.auto)el.play().catch(()=>{});
  }
  $('#vprev').style.display=$('#vnext').style.display=V.list.length>1?'':'none';
}
function vwOpenTab(){
  if(V.ta){
    const txt=V.ta.value;
    if(V.blob){try{URL.revokeObjectURL(V.blob)}catch(_){}}
    V.blob=URL.createObjectURL(new Blob([txt],{type:'text/plain;charset=utf-8'}));
    window.open(V.blob,'_blank','noopener');
    return;
  }
  const u=V.blob||V.url||(V.it?'/api/dl?path='+enc(V.it.path):'');
  if(u)window.open(u,'_blank','noopener');
}
function vwPlaceMin(v){if(!v||!v.classList.contains('vw-min'))return;const p=S.pf;if(p.vx!=null&&p.vy!=null){const w=v.offsetWidth||260,h=v.offsetHeight||48;const x=Math.min(Math.max(4,+p.vx),Math.max(4,innerWidth-w-4));const y=Math.min(Math.max(4,+p.vy),Math.max(4,innerHeight-h-4));v.style.left=x+'px';v.style.top=y+'px';v.style.right='auto';v.style.bottom='auto'}else{v.style.left=v.style.top=v.style.right=v.style.bottom=''}}
function vwToggleMin(){const v=$('#vw'),min=v.classList.toggle('vw-min');const ic=$('#vmin i');if(ic)ic.className='fa-solid '+(min?'fa-window-maximize':'fa-window-minimize');if(min)vwPlaceMin(v);else{v.classList.remove('vw-drag');v.style.left=v.style.top=v.style.right=v.style.bottom=''}}
(()=>{const v=$('#vw'),hd=v?.querySelector('.vwh');if(!v||!hd)return;let on=0,moved=0,dx=0,dy=0,sx=0,sy=0;hd.addEventListener('pointerdown',e=>{if(!v.classList.contains('vw-min')||e.target.closest('button'))return;const rc=v.getBoundingClientRect();dx=e.clientX-rc.left;dy=e.clientY-rc.top;sx=e.clientX;sy=e.clientY;on=1;moved=0;try{hd.setPointerCapture(e.pointerId)}catch(_){}});hd.addEventListener('pointermove',e=>{if(!on)return;if(!moved&&Math.hypot(e.clientX-sx,e.clientY-sy)<5)return;if(!moved){moved=1;v.classList.add('vw-drag')}const w=v.offsetWidth||260,h=v.offsetHeight||48;const x=Math.min(Math.max(4,e.clientX-dx),Math.max(4,innerWidth-w-4));const y=Math.min(Math.max(4,e.clientY-dy),Math.max(4,innerHeight-h-4));v.style.left=Math.round(x)+'px';v.style.top=Math.round(y)+'px';v.style.right='auto';v.style.bottom='auto'});const end=()=>{if(!on)return;on=0;v.classList.remove('vw-drag');if(moved){const rc=v.getBoundingClientRect();S.pf.vx=Math.round(rc.left);S.pf.vy=Math.round(rc.top);save()}};hd.addEventListener('pointerup',end);hd.addEventListener('pointercancel',end);addEventListener('resize',()=>vwPlaceMin(v));})();
function vwToggleFull(){const c=$('#vwb');if(!document.fullscreenElement){c.requestFullscreen?.().catch(()=>{});const ic=$('#vfull i');if(ic)ic.className='fa-solid fa-compress'}else{document.exitFullscreen?.().catch(()=>{});const ic=$('#vfull i');if(ic)ic.className='fa-solid fa-expand'}}
document.addEventListener('fullscreenchange',()=>{const ic=$('#vfull i');if(ic)ic.className='fa-solid '+(document.fullscreenElement?'fa-compress':'fa-expand')});
function vnav(d){if(V.list.length<2||V.ta)return;V.i=(V.i+d+V.list.length)%V.list.length;const it=V.list[V.i];logHistory(it.path,it.n,false,'opened',it.b||0);showMedia(it)}
async function fetchTextFallback(path){
  const urls=[
    '/api/dl?path='+enc(path),
    '/api/dl?inline=1&path='+enc(path),
    '/api/serve?path='+enc(path)
  ];
  let lastErr=null;
  for(const u of urls){
    try{
      const r=await fetch(u,{credentials:'same-origin'});
      if(r.status==401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
      if(!r.ok){lastErr=new Error('HTTP '+r.status);continue}
      const ct=(r.headers.get('content-type')||'').toLowerCase();
      const raw=await r.text();
      if(ct.includes('application/json')&&raw.trim().startsWith('{')){
        try{
          const pj=JSON.parse(raw);
          if(pj&&typeof pj.content==='string')return{content:pj.content,enc:pj.enc||'utf-8',crlf:!!pj.crlf};
          if(pj&&pj.ok===false&&pj.error){lastErr=new Error(pj.error);continue}
        }catch(_){}
      }
      if(raw.includes('\x00'))throw new Error('Binary file');
      return{content:raw,enc:'utf-8',crlf:/\r\n/.test(raw)};
    }catch(e){
      if(e&&e.message=='Binary file')throw e;
      lastErr=e;
    }
  }
  throw lastErr||new Error('Could not read file');
}
async function viewText(it){
  showVW(it);V.ta=null;V.dirty=0;
  $('#vwb').innerHTML='<div class="s-isub" style="padding:24px">Loading…</div>';
  let j;
  try{j=await api.read(it.path)}
  catch(e){
    if(e&&e.message=='Binary file'){
      if(!V.it||V.it.path!=it.path)return;
      $('#vw').classList.remove('on');$('#vwb').innerHTML='';V.it=null;
      toast('Binary file. Use Download to save it.',4200);return;
    }
    try{j=await fetchTextFallback(it.path)}
    catch(fe){
      if(!V.it||V.it.path!=it.path)return;
      $('#vw').classList.remove('on');$('#vwb').innerHTML='';V.it=null;
      toast(fe.message=='Binary file'?'Binary file. Use Download to save it.':(fe.message||e.message),4200);return;
    }
  }
  if(!V.it||V.it.path!=it.path)return;
  const txt=typeof j.content==='string'?j.content:String(j.content||'');
  V.enc=j.enc||'utf-8';
  V.crlf=!!j.crlf;V.orig=txt.replace(/\r\n/g,'\n');
  V.url='/api/dl?path='+enc(it.path);
  const ta=document.createElement('textarea');ta.className='ed'+(S.pf.wrap?'':' nw');ta.spellcheck=false;ta.setAttribute('autocapitalize','off');ta.setAttribute('autocorrect','off');ta.setAttribute('wrap',S.pf.wrap?'soft':'off');ta.value=V.orig;
  ta.addEventListener('input',()=>{V.dirty=ta.value!==V.orig;$('#vdirty').textContent=V.dirty?'● unsaved':'';$('#vsave').disabled=!V.dirty});
  ta.addEventListener('keydown',e=>{if(e.key=='Tab'){e.preventDefault();ta.setRangeText('\t',ta.selectionStart,ta.selectionEnd,'end');ta.dispatchEvent(new Event('input'))}});
  $('#vwb').innerHTML='';$('#vwb').appendChild(ta);V.ta=ta;
  $('#vsave').style.display='';$('#vsave').disabled=true;
  $('#vrel').style.display='';$('#vtab').style.display='';
  if(isHtml(it)){$('#vweb').style.display='';$('#vweb').title='View as web page';$('#vweb').innerHTML='<i class="fa-solid fa-globe"></i>'}
}
async function vReload(){
  const it=V.it;if(!it)return;
  if(V.prev){vWeb();return}
  if(V.dirty){dlg('Unsaved changes','Reload '+esc(it.n)+' from disk and discard edits?','Reload',()=>viewText(it),1);return}
  await viewText(it);toast('Reloaded '+it.n,1400);
}
async function vWeb(){
  const it=V.it;if(!it)return;
  if(V.prev){await viewText(it);return}
  if(V.dirty){await saveText();if(V.dirty)return}
  const html=V.ta?V.ta.value:V.orig;
  V.prev=1;
  if(V.blob){try{URL.revokeObjectURL(V.blob)}catch(_){}}
  V.blob=URL.createObjectURL(new Blob([html],{type:'text/html;charset=utf-8'}));
  const iframe=document.createElement('iframe');
  iframe.className='wv';
  iframe.setAttribute('sandbox','allow-scripts allow-same-origin allow-forms allow-popups allow-downloads allow-modals');
  iframe.src=V.blob;
  $('#vwb').innerHTML='';$('#vwb').appendChild(iframe);V.ta=null;
  $('#vsave').style.display='none';$('#vdirty').textContent='';
  $('#vtab').style.display='';
  $('#vweb').title='Back to code';$('#vweb').innerHTML='<i class="fa-solid fa-code"></i>';
}
async function saveText(){
  if(!V.ta||!V.dirty)return;const it=V.it,btn=$('#vsave');btn.disabled=true;btn.textContent='Saving…';
  try{
    let c=V.ta.value;if(V.crlf)c=c.replace(/\n/g,'\r\n');
    const j=await api.save({path:it.path,content:c,enc:V.enc});
    V.orig=V.ta.value;V.dirty=0;$('#vdirty').textContent='';
    logHistory(it.path,it.n,false,'edited',V.orig.length);
    toast('Saved '+it.n+' ('+j.how+')');reload();loadInfo();
  }catch(e){btn.disabled=false;toast(e.message,5200)}
  finally{btn.textContent='Save'}
}

function uploadFiles(files){
  files=[...files];if(!files.length)return;
  const dir=S.p,card=$('#upc');let i=0,ok=0;const fail=[];
  card.classList.add('on');if($('#upx'))$('#upx').style.display='none';
  const next=()=>{
    if(i>=files.length){
      card.classList.remove('on');$('#upb').style.width='0';
      toast(fail.length?`Uploaded ${ok}, failed ${fail.length}: ${fail[0]}`:`Uploaded ${ok} file${ok==1?'':'s'} to ${dir}`,fail.length?6000:2800);
      if(S.p==dir)reload();loadInfo();return;
    }
    const f=files[i++];
    $('#upn').textContent=`Uploading ${i}/${files.length} · ${f.name}`;$('#upp').textContent='0%';$('#upb').style.width='0';
    const sendOne=(ep,canFallback)=>{
      const x=new XMLHttpRequest();
      x.open('POST',ep);
      x.setRequestHeader('X-FV','1');x.setRequestHeader('X-FV-Auto',S.pf.automount?'1':'0');x.setRequestHeader('X-FV-Ovl',S.pf.ovl?'1':'0');
      x.upload.onprogress=e=>{if(e.lengthComputable){const p=Math.round(e.loaded*100/e.total);$('#upp').textContent=p+'%';$('#upb').style.width=p+'%'}};
      x.onload=()=>{
        if(x.status==404&&canFallback){sendOne('/api/upload?dir='+enc(dir)+'&name='+enc(f.name),false);return}
        let j={};try{j=JSON.parse(x.responseText)}catch(e){}
        if(x.status==401){location.replace('/');return}
        if(j.ok){ok++;logHistory(j.path||jp(dir,f.name),j.name||f.name,false,'uploaded',j.size||f.size||0);if(j.notes&&j.notes.length)RMN=j.notes.join(' · ')}else fail.push(f.name+': '+(j.error||j.detail||'HTTP '+x.status));
        next();
      };
      x.onerror=()=>{fail.push(f.name+': Lost connection to AnTool');next()};
      x.send(f);
    };
    sendOne('/api/fs/upload?dir='+enc(dir)+'&name='+enc(f.name)+'&overwrite=0',true);
  };
  next();
}

const A={
  menu:()=>side(1),side0:()=>side(0),
  hist:openHistoryPanel,hclose:closeHistoryPanel,hsopen:toggleHistSearch,hsclr:clearHistSearch,hview:toggleHistView,hselx:clearHistSel,hselall:toggleHistSelectAll,hselall2:selectAllHist,hrefresh:loadHistory,hclear:clearAllHistory,hflt:el=>setHistFilter(el.dataset.filter),hrmsel:()=>removeHistoryPaths([...S.histSel]),hdelsel:()=>deleteHistoryItemsFromDevice([...S.histSel]),
  sett:()=>{side(0);$('#sp').classList.add('on');syncPanels()},sback:()=>{$('#sp').classList.remove('on');syncPanels()},
  tgl:el=>setp(el.dataset.k,S.pf[el.dataset.k]?0:1),
  seg:el=>{setp(el.dataset.k,el.dataset.v);if(el.dataset.v=='hold')toast('Press and hold an item to open its menu')},
  acc:el=>setp('accent',el.dataset.v||null),
  lnk:el=>{const k=el.dataset.k,t=k=='def'?'Default Folder':'Display Name';dlg(t,'<input class="inp" id="dv">','Save',()=>{const v=$('#dv').value.trim();if(v)setp(k,k=='def'?cleanP(v):v)});const i=$('#dv');i.value=S.pf[k];i.select()},
  act:el=>el.dataset.k=='dv_users'?(A.sback(),openUsersPanel()):el.dataset.k=='dv_apps'?(A.sback(),openAppsPanel()):el.dataset.k=='dv_sys'?(A.sback(),openSystemPanel()):el.dataset.k=='hopen'?(A.sback(),openHistoryPanel()):el.dataset.k=='hclr'?clearAllHistory():el.dataset.k=='mounts'?openMounts():el.dataset.k=='cache'?api.call('POST','/api/thumbs/clear',{}).then(j=>{S.tv=Date.now();render();toast('Thumbnail cache cleared ('+j.removed+' files)')}).catch(e=>toast(e.message,3500)):dlg('Reset all settings','Restore the default preferences? Your files are not touched.','Reset',()=>{
    S.pf={...PF0};S.view='grid';S.sort='name';S.favOnly=false;S.histFilter='all';if(typeof DV!=='undefined'&&DV)DV.sysMounts=false;save();writeSettingsFile(true);ap();rs();reload();toast('Settings reset')
  },1),
  up:()=>nav(isArchP(S.p)?archUp(S.p):dn(S.p)),
  fab:()=>sheet(!$('#sheet').classList.contains('open')),
  full:()=>{sheet(false);document.documentElement.requestFullscreen?.().catch(()=>{})},
  upl:()=>{sheet(false);$('#fup').click()},
  nfold:()=>{sheet(false);newDlg(1)},mnew:()=>{sheet(false);newDlg(0)},
  nt:el=>$$('#db .seg-btn').forEach(b=>b.classList.toggle('active',b==el)),
  tab:el=>{S.act=+el.dataset.i;nav(S.tabs[S.act].p,1)},
  tabx:el=>{if(S.tabs.length<2)return;const i=+el.dataset.i,t=S.tabs[i];Object.keys(S.sm).forEach(k=>k.startsWith(t.id+'|')&&delete S.sm[k]);if((S.sk||'').startsWith(t.id+'|'))S.sk=null;S.tabs.splice(i,1);S.act=Math.max(0,Math.min(i<S.act?S.act-1:S.act,S.tabs.length-1));nav(S.tabs[S.act].p,1)},
  ntab:()=>{const go=p=>{S.tabs.push({p:cleanP(p),id:++S.tid});S.act=S.tabs.length-1;nav(p,1)};S.pf.ntb=='ask'?dlg('New Tab','<input class="inp" id="dv" placeholder="/sdcard/Download">','Open',()=>go($('#dv').value.trim()||'/')):go(S.pf.def)},
  mmenu:el=>menu(di('mnew','fa-plus','New')+di('hist','fa-clock-rotate-left','History')+di('dv_users','fa-users','Users')+di('dv_apps','fa-border-all','Apps & Services')+di('dv_sys','fa-microchip','System Info')+di('up','fa-arrow-up','Go up')+di('goto','fa-location-arrow','Go to…')+di('refresh','fa-rotate-right','Refresh')+di('selall','fa-check-double','Select all')+di('cpath','fa-link','Copy path')+sep+`<div class="di" data-a="hid"><i class="fa-solid fa-eye-slash"></i>Show hidden<input type="checkbox" ${S.pf.hid?'checked':''} style="margin-left:auto;width:16px;height:16px;accent-color:var(--accent);pointer-events:none"></div>`+`<div class="di" data-a="lowcpu"><i class="fa-solid fa-bolt"></i>Low CPU mode<input type="checkbox" ${S.pf.perf=='low'?'checked':''} style="margin-left:auto;width:16px;height:16px;accent-color:var(--accent);pointer-events:none"></div>`+sep+di('brn','fa-pen-to-square','Batch Rename')+di('bperm','fa-shield-halved','Batch Permissions')+di('mnts','fa-hdd','Partitions (mount)')+sep+di('tA','fa-music','Audio Converter')+di('tV','fa-film','Video Converter')+di('tI','fa-image','Image Converter')+'',el),
  smenu:el=>{const a=(c)=>c?' act':'';menu('<div class="di-label">View</div>'+di('sview','fa-grip','Grid','data-v="grid"',a(S.view=='grid'))+di('sview','fa-list','List','data-v="list"',a(S.view=='list'))+sep+'<div class="di-label">Sort by</div>'+[['name','fa-font','Name'],['size','fa-weight-hanging','Size'],['date','fa-calendar','Date'],['type','fa-tag','Type']].map(([v,i,l])=>di('ssort',i,l,`data-v="${v}"`,a(S.sort==v))).join('')+sep+di('sfav','fa-star','Starred only','',a(S.favOnly)),el)},
  sview:el=>{S.view=el.dataset.v;S.pf.view=S.view;save();render()},ssort:el=>{S.sort=el.dataset.v;S.pf.sort=S.sort;save();render()},
  goto:gotoDlg,refresh,brn,
  selall:()=>{S.sel.size==S.v.length?S.sel.clear():S.v.forEach(i=>S.sel.add(i.path));selUI()},
  cpath:()=>{try{navigator.clipboard.writeText(S.p)}catch(e){}toast('Path copied')},
  hid:()=>setp('hid',S.pf.hid?0:1),lowcpu:()=>setp('perf',S.pf.perf=='low'?'normal':'low'),
  sopen:()=>{$('#sbar').classList.add('on');$('#sq').focus()},sclose,sclr:()=>{$('#sq').value='';S.q='';S.sres=null;++S.sn;clearTimeout(S.st);render();$('#sq').focus()},
  selx:()=>{S.sel.clear();selUI()},
  scopy:()=>clip(selItems(),0),scut:()=>clip(selItems(),1),
  sdl:()=>dl(selItems()),
  szip:()=>{const a=selItems();if(!a.length)return;
    if(window.AnToolOpenCompressModal){window.AnToolOpenCompressModal(a.map(x=>x.path),S.p);return}
    mut(async()=>{const j=await api.zip({paths:a.map(x=>x.path),dir:S.p});if(j&&j.name)logHistory(jp(S.p,j.name),j.name,false,'created',0);return j},j=>'Created archive '+j.name).then(()=>{S.sel.clear();selUI()})},
  sdel:()=>del(selItems()),
  paste:()=>{if(!S.cb)return;const c=S.cb,n=c.paths.length;
    mut(()=>api.transfer({paths:c.paths,dest:S.p},c.cut),()=>(c.cut?'Moved ':'Pasted ')+n+(n==1?' item':' items')).then(j=>{if(!j)return;if(j.failed&&j.failed.length){c.paths=j.failed.map(f=>f.path);return}S.cb=null;$('#pf').classList.remove('on')})},
  dots:el=>fopts(S.v[+el.dataset.i],el),
  isel:el=>{if(S.lpd){S.lpd=0;return}tsel(S.v[+el.closest('.fi').dataset.i])},
  sinv:()=>{const all=pool().filter(i=>S.v.includes(i));S.sel=new Set(all.filter(i=>!S.sel.has(i.path)).map(i=>i.path));selUI()},
  thm:()=>setp('theme',document.documentElement.dataset.theme=='dark'?'light':'dark'),
  sfav:()=>{S.favOnly=!S.favOnly;saveState();render();toast(S.favOnly?'Showing starred only':'Showing all items')},
  fav:()=>{const p=S.ci.path,a=S.fav.has(p);a?S.fav.delete(p):S.fav.add(p);ff();render();toast(a?'Star removed':'Starred '+S.ci.n)},
  dup:()=>mut(()=>api.duplicate({path:S.ci.path}),j=>'Duplicated as '+j.name),
  info:()=>{const it=S.ci,m=mode(it);dlg('Properties',`<div class="rn" style="max-height:none;color:var(--text)"><b>Name</b> ${esc(it.n)}<br><b>Path</b> ${esc(it.path)}<br><b>Type</b> ${it.d?'folder':esc(it.t)}<br><b>Size</b> ${it.d?'—':esc(it.s)+' ('+it.b.toLocaleString()+' bytes)'}<br><b>Modified</b> ${fd(it.m,1)}<br><b>Mode</b> ${esc(it.perm)} (${oct(m)})<br><b>Owner</b> ${esc(it.o)}:${esc(it.g)}<br><b>Starred</b> ${S.fav.has(it.path)?'yes':'no'}</div>`,'Close')},
  open:()=>openItem(S.ci),dl1:()=>dl([S.ci]),
  ren:()=>renDlg(S.ci),cp:()=>clip([S.ci],0),cut:()=>clip([S.ci],1),sel1:()=>tsel(S.ci),del:()=>del([S.ci]),perm:()=>openPerm(S.ci),
  bit:el=>{P.m^=+el.dataset.b;paint()},pre:el=>{P.m=parseInt(el.dataset.v,8);paint()},
  pclose:closePerm,papply:applyPerm,
  bperm:openBP,sperm:openBP,bpclose:closeBP,bpseg:el=>{BP.scope=el.dataset.v;bpSeg()},bppre:el=>{$('#bpf').value=el.dataset.f;$('#bpd').value=el.dataset.d},bpapply:bpApply,mnts:openMounts,mnt:mntAct,dclose:closeDlg,
  bclose,bseg:el=>{B[el.dataset.k]=el.dataset.v;bSeg();bTargets()},bprev:()=>bPreview(),bapply:bApply,
  vclose:()=>closeVW(),vprev:()=>vnav(-1),vnext:()=>vnav(1),vdl:()=>V.it&&dl([V.it]),vsave:saveText,vrel:vReload,vweb:vWeb,vopen:()=>vWeb(),vtab:vwOpenTab,vmin:vwToggleMin,vfull:vwToggleFull,
  tA:()=>toolOpen('audio'),tV:()=>toolOpen('video'),tI:()=>toolOpen('image'),tsg:el=>{TS.v[+el.dataset.i]=+el.dataset.j;tdlg()},conv:()=>toolOpen(S.ci.t,[S.ci]),imt:el=>imgT(el.dataset.o),hw:el=>{const f=$('#vwb iframe');if(f){f.style.flexShrink='0';f.style.width=el.dataset.w;f.style.boxShadow=el.dataset.w=='100%'?'none':'0 0 0 1px var(--border)'}},
  fabr:()=>{S.pf.fx=S.pf.fy=null;S.pf.fp='right';save();ap();rs();toast('FAB position reset')},
  lock:()=>api.call('POST','/api/logout',{}).finally(()=>location.replace('/'))
};

document.addEventListener('click',e=>{
  const t=e.target,cx=$('#cx');
  const cxOpen=cx&&cx.style.display==='block';
  const hitAct=t.closest('[data-a]');
  if(t.closest('#cx')){/* clicked inside menu */_ddWasOpen=false;if(hitAct)closeDD();}
  else{_ddWasOpen=cxOpen&&!!hitAct&&hitAct===_ddEl;if(!S.lpd&&!_ddWasOpen)closeDD();}
  if(t.id=='pmo')return closePerm();
  if(t.id=='bpm')return closeBP();
  if(t.id=='dlg')return A.dclose();
  let el=t.closest('[data-go]');if(el){side(0);return nav(el.dataset.go)}
  el=t.closest('[data-a]');if(el){if(cxOpen&&el!==_ddEl&&!t.closest('#cx'))closeDD();const fn=A[el.dataset.a];if(typeof fn==='function')return fn(el,e);}
  el=t.closest('.fi');if(el){
    if(S.lpd){S.lpd=0;return}
    const it=S.v[+el.dataset.i];if(S.sel.size)return tsel(it);
    openItem(it);
  }
});
let lp,lf;const fg=$('#fg');document.addEventListener('pointerdown',()=>{S.lpd=0},true);fg.addEventListener('contextmenu',e=>e.preventDefault());
fg.addEventListener('pointerdown',e=>{const f=e.target.closest('.fi');if(!f||e.target.closest('.dots,.cbx'))return;lf=f;f.classList.add('pr');lp=setTimeout(()=>{S.lpd=1;f.classList.remove('pr');$('#cx').style.display='none';if(S.pf.vibrate)navigator.vibrate?.(14);const it=S.v[+f.dataset.i];S.pf.opt=='hold'&&!S.sel.size?fopts(it,f):tsel(it)},450)});
['pointerup','pointermove','pointercancel'].forEach(v=>fg.addEventListener(v,()=>{clearTimeout(lp);lf?.classList.remove('pr')}));
$('#hist-list').addEventListener('click',handleHistClick);
$('#hist-search-inp').addEventListener('input',e=>{S.histSearch=e.target.value;applyHistFilterAndRender()});
$('#sq').addEventListener('input',e=>{S.q=e.target.value;S.sres=null;clearTimeout(S.st);++S.sn;render();if(S.q.trim())S.st=setTimeout(()=>doSearch(S.q),250)});
$('#po').addEventListener('input',e=>{const v=e.target.value.replace(/[^0-7]/g,'').slice(0,3);e.target.value=v;if(v.length==3){P.m=parseInt(v,8);paint()}});
$('#po').addEventListener('blur',paint);
$('#fup').addEventListener('change',e=>{uploadFiles(e.target.files);e.target.value=''});
['dragenter','dragover'].forEach(v=>addEventListener(v,e=>{if(e.dataTransfer&&[...(e.dataTransfer.types||[])].includes('Files')){e.preventDefault();document.documentElement.classList.add('drag')}}));
addEventListener('dragleave',e=>{if(!e.relatedTarget)document.documentElement.classList.remove('drag')});
addEventListener('drop',e=>{document.documentElement.classList.remove('drag');if(e.dataTransfer&&e.dataTransfer.files&&e.dataTransfer.files.length){e.preventDefault();uploadFiles(e.dataTransfer.files)}});
document.addEventListener('keydown',e=>{
  if($('#vw').classList.contains('on')){
    const dlgOn=$('#dlg').classList.contains('on');
    if(e.key=='Escape'&&!dlgOn){closeVW();return}
    if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()=='s'&&V.ta){e.preventDefault();saveText();return}
    if(!V.ta&&e.key=='ArrowLeft')vnav(-1);if(!V.ta&&e.key=='ArrowRight')vnav(1);
  }
  if(e.key=='Escape'){if($('#dlg').classList.contains('on')){A.dclose();return}if($('#history-panel').classList.contains('on')){closeHistoryPanel();return}
    if($('#users-panel').classList.contains('on')||$('#apps-panel').classList.contains('on')||$('#system-panel').classList.contains('on')){dvCloseAll();return}bclose();closePerm();closeBP();A.dclose();A.sback();side(0);sheet(false);S.sel.clear();selUI()}
  if(e.key=='Enter'&&e.target.closest('#dlg')&&e.target.tagName=='INPUT')$('#dok').click();
});
addEventListener('beforeunload',e=>{if(V.dirty){e.preventDefault();e.returnValue=''}});

function faCheck(){
  const p=document.createElement('i');p.className='fa-solid fa-folder';p.style.cssText='position:absolute;left:-99px';document.body.appendChild(p);
  const c=getComputedStyle(p,'::before').content;p.remove();
  if(c&&c!='none'&&c!='normal')return;
  const EM={'folder':'📁','file-image':'🖼','file-video':'🎞','file-audio':'🎵','file-lines':'📄','file-code':'📝','file-zipper':'🗜','file-pdf':'📕','file-excel':'📊','android':'🤖','file':'📄','moon':'🌙','sun':'☀','ellipsis-vertical':'⋮','bars':'☰','sliders':'⚙','magnifying-glass':'🔍','arrow-up':'↑','arrow-left':'←','xmark':'✕','plus':'+','minus':'−','paste':'📋','expand':'⛶','upload':'⬆','folder-plus':'📁','hdd':'💾','user':'👤','mobile-screen':'📱','house':'🏠','image':'🖼','music':'🎵','film':'🎬','download':'⬇','gear':'⚙','copy':'⧉','scissors':'✂','right-left':'⇄','trash':'🗑','check':'✓','star':'★','folder-open':'📂','rotate-right':'↻','location-arrow':'➤','check-double':'✓','link':'🔗','eye-slash':'🙈','bolt':'⚡','pen-to-square':'✎','pen':'✎','clone':'⧉','square-check':'☑','circle-info':'ⓘ','shield-halved':'🛡','chevron-right':'›','chevron-left':'‹','rotate-left':'↺','lock':'🔒','triangle-exclamation':'⚠','grip':'▦','list':'☰','font':'A','weight-hanging':'⚖','calendar':'📅','tag':'🏷','floppy-disk':'💾','clock-rotate-left':'🕘','eraser':'⌫','trash-can':'🗑','layer-group':'▤','photo-film':'🎞','html5':'🌐','folder-tree':'🌲','users':'👥','user-plus':'👤','grid-2':'▦','border-all':'▦','microchip':'💻','stethoscope':'🩺','toolbox':'🧰','power-off':'⏻','broom':'🧹','snowflake':'❄','share-from-square':'↗','stop':'■','play':'▶'};
  const st=document.createElement('style');st.textContent='[class*="fa-"]{font-style:normal;font-family:system-ui,sans-serif;font-weight:400}'+Object.keys(EM).map(k=>'.fa-'+k+'::before{content:"'+EM[k]+'"}').join('')+'.fa-3x{font-size:3em}';document.head.appendChild(st);
}

const TH=[
['Classic',4,'','18181A','F5A623','F4F1EE','C77700'],
['Skeuomorphism',6,'','25272B','D4A25A','E7E2D8','7A5230'],
['Retro Y2K',10,'','1A1033','00E5FF','D9DEEA','2D7BFF'],
['Aero Glass',14,'aero','0B1E3F','7FB8FF','CFE6FF','1F6FD1'],
['Blur',16,'blur','12141C','6EA8FF','E8ECF4','2563EB'],
['Frosted Glass',18,'frost','1B1F2B','A5C8FF','DDE3EE','3B6FD8'],
['Decorative Glass',18,'frost','140F24','B388FF','F1EAFB','7C4DFF',1],
['Liquid Glass',24,'liquid','0A0C14','7DD3FC','E6EAF2','0A84FF'],
['Flat Design',2,'','1F2933','F59E0B','FFFFFF','F59E0B'],
['Minimalism',0,'','0E0E0E','EDEDED','FFFFFF','111111'],
['Material 3',16,'','1B1B1F','AEC6FF','FDFBFF','415F91'],
['Neumorphism',20,'','25282E','8FA8FF','E3E7EE','4C6EF5'],
['Claymorphism',22,'','1E1B2E','9A8CFF','FFF4EC','E8743B'],
['Bento Grid',18,'','0F1115','4ADE80','EEF0F4','0F766E'],
['Aurora Glow',14,'blur','070A12','00E5A0','F6F8FF','00A87A',1],
['Neubrutalism',0,'','111111','FFE14D','FFF8E1','FF6B9A'],
['3D & Spatial',20,'frost','0B0D13','8AB4FF','E9EDF5','3B5BDB',1]];
const HV=new Set([4,5,6,7,8,15,17]),rg=a=>'rgb('+a.map(Math.round)+')',THK=['--bg','--surface','--surface2','--border','--text','--text2','--bar','--hi','--lo','--r','--cr'];
function tha(){
  const p=S.pf,r=document.documentElement,b=document.body,st=r.style,id=+p.th||0,t=TH[id-1],dk=r.dataset.theme=='dark',set=(k,v)=>st.setProperty(k,v);
  for(let i=0;i<=17;i++)b.classList.remove('th-'+i);
  THK.forEach(k=>st.removeProperty(k));
  const cw=p.cr=='def'?(t?t[1]:null):p.cr=='x'?+p.crv:+p.cr,cc=p.ccr=='def'?(t?t[1]:null):+p.ccr;
  if(t){
    const bg=hx(dk?t[3]:t[5]),W=[255,255,255],K=[0,0,0],tx=dk?[237,237,237]:[22,24,29];
    set('--bg',rg(bg));set('--surface',rg(mx(bg,W,dk?.05:.6)));set('--surface2',rg(mx(bg,dk?W:K,dk?.1:.05)));
    set('--border',rg(mx(bg,dk?W:K,dk?.16:.14)));set('--text',rg(tx));set('--text2',rg(mx(tx,bg,.45)));
    set('--hi',dk?rg(mx(bg,W,.08)):'#fff');set('--lo',rg(mx(bg,K,dk?.35:.18)));
    if(!p.accent){let a=hx(dk?t[4]:t[6]);if(cr(a,bg)<3)a=fit(a,bg,3);set('--accent',rg(a));set('--dim','rgba('+a.map(Math.round)+',.15)');set('--onacc',(.299*a[0]+.587*a[1]+.114*a[2])/255>.6?'#08130b':'#fff')}
    if(id==2)set('--bar',dk?'linear-gradient(#4b4f58,#2c2e33)':'linear-gradient(#f3eee4,#d8d0c0)');
    if(id==3)set('--bar',dk?'linear-gradient(90deg,#3b1d7a,#7a2a9e)':'linear-gradient(90deg,#c9d6ff,#f0c9ff)');
    b.classList.add('th-'+id)}
  if(cw==null){b.classList.remove('cr')}else{set('--cr',cw+'px');b.classList.add('cr')}
  if(cc!=null)set('--r',cc+'px');
  const f=document.querySelector('.fab[data-a="fab"]'),fz={small:40,normal:56,large:72}[p.fz]||56;set('--fz',fz+'px');
  b.classList.toggle('fl',p.fp=='left');b.classList.toggle('fc',p.fp=='center');
  if(p.fx!=null){f.style.left=Math.min(p.fx,innerWidth-fz-4)+'px';f.style.top=Math.min(p.fy,innerHeight-fz-4)+'px';f.style.right=f.style.bottom='auto'}
  else{f.style.left=f.style.top=f.style.right=f.style.bottom=''}
}
function ap(){ap0();try{tha();tha2()}catch(e){console.error('theme error',e)}}
const FD={t:0,on:0,sup:0};
(()=>{const f=document.querySelector('.fab[data-a="fab"]');
  f.addEventListener('pointerdown',e=>{const rc=f.getBoundingClientRect();FD.dx=e.clientX-rc.left;FD.dy=e.clientY-rc.top;FD.sx=e.clientX;FD.sy=e.clientY;
    FD.t=setTimeout(()=>{FD.on=1;f.classList.add('lift');navigator.vibrate?.(15);try{f.setPointerCapture(e.pointerId)}catch(x){}},400)});
  f.addEventListener('pointermove',e=>{
    if(!FD.on){if(FD.t&&Math.hypot(e.clientX-FD.sx,e.clientY-FD.sy)>10){clearTimeout(FD.t);FD.t=0}return}
    const w=f.offsetWidth,x=Math.min(Math.max(e.clientX-FD.dx,4),innerWidth-w-4),y=Math.min(Math.max(e.clientY-FD.dy,60),innerHeight-w-4);
    Object.assign(f.style,{left:x+'px',top:y+'px',right:'auto',bottom:'auto'})});
  const end=()=>{clearTimeout(FD.t);FD.t=0;if(!FD.on)return;FD.on=0;f.classList.remove('lift');FD.sup=1;setTimeout(()=>FD.sup=0,350);
    const rc=f.getBoundingClientRect(),x=rc.left+rc.width/2<innerWidth/2?12:innerWidth-rc.width-12;
    f.style.left=x+'px';S.pf.fx=x;S.pf.fy=Math.round(rc.top);S.pf.fp='custom';save();rs();toast('Button moved. Reset it in Settings')};
  f.addEventListener('pointerup',end);f.addEventListener('pointercancel',end);
  addEventListener('click',e=>{if(FD.sup){e.stopPropagation();e.preventDefault();FD.sup=0}},true);
  addEventListener('resize',tha)})();

const TL={
audio:{ti:'Audio Converter',ic:'fa-music',ext:['mp3','aac','ogg','flac','wav','opus'],o:[['Format',['MP3','AAC','OGG','FLAC','WAV','OPUS']],['Bitrate',['96k','128k','192k','256k','320k']],['Sample rate',['44.1 kHz','48 kHz']],['Channels',['Stereo','Mono']]]},
video:{ti:'Video Converter',ic:'fa-film',ext:['mp4','mkv','webm','avi'],o:[['Container',['MP4','MKV','WEBM','AVI']],['Resolution',['Original','1080p','720p','480p']],['Quality',['High','Medium','Low']],['Frame rate',['Original','30 fps','24 fps']],['Audio',['Keep','Remove']]]},
image:{ti:'Image Converter',ic:'fa-image',ext:['jpg','png','webp','avif'],o:[['Format',['JPG','PNG','WEBP','AVIF']],['Quality',['High','Medium','Low']],['Size',['Original','50%','25%']]]}};
let TS=null;
function toolOpen(k,fl){
  const its=fl||(S.sel.size?S.v.filter(x=>S.sel.has(x.path)&&x.t==k):S.v.filter(x=>!x.d&&x.t==k));
  if(!its.length){toast('No '+k+' files here. Select some or open a folder that has them',2800);return}
  TS={k,its,v:TL[k].o.map(()=>0),keep:1};tdlg()}
function tdlg(){const T=TL[TS.k],n=TS.its.length;
  dlg(T.ti,`<div class="s-isub" style="margin-bottom:8px"><i class="fa-solid ${T.ic}"></i> ${n} file${n>1?'s':''}: ${esc(TS.its.slice(0,3).map(x=>x.n).join(', '))}${n>3?' ...':''}</div>`+T.o.map((o,i)=>`<div class="bfld"><div class="blab">${o[0]}</div><div class="seg-row">${o[1].map((m,j)=>`<button class="seg-btn${TS.v[i]==j?' active':''}" data-a="tsg" data-i="${i}" data-j="${j}">${m}</button>`).join('')}</div></div>`).join('')+`<label class="s-isub" style="display:flex;gap:8px;align-items:center"><input type="checkbox" ${TS.keep?'checked':''} onchange="TS.keep=this.checked"> Keep the original files</label>`,'Convert',tgo)}
async function tgo(){
  const T=TL[TS.k],{its,v,keep}=TS;
  try{
    const j=await api.start('/api/convert',{kind:TS.k,paths:its.map(x=>x.path),opts:T.o.map((o,i)=>o[1][v[i]]),keep:!!keep});
    S.sel.clear();selUI();await reload();
    toast(T.ti+' finished: '+j.done+' file'+(j.done==1?'':'s')+' created'+(j.failed&&j.failed.length?' · '+j.failed.length+' failed: '+j.failed[0].error:''),4200);
  }catch(e){toast(e.message,5200)}
}
let IM={z:1,r:0,fx:1};
function imgT(o){if(o=='in')IM.z=Math.min(4,IM.z+.25);if(o=='out')IM.z=Math.max(.25,IM.z-.25);if(o=='rot')IM.r=(IM.r+90)%360;if(o=='flip')IM.fx*=-1;if(o=='fit')IM={z:1,r:0,fx:1};
  const a=$('#vwb img');if(a)a.style.transform=`rotate(${IM.r}deg) scale(${IM.z*IM.fx},${IM.z})`}
const sm0=showMedia;showMedia=function(it){sm0(it);if(it.t!='image')return;IM={z:1,r:0,fx:1};
  const d=document.createElement('div');d.className='imt';
  d.innerHTML=[['out','fa-minus','Zoom out'],['in','fa-plus','Zoom in'],['rot','fa-rotate-right','Rotate'],['flip','fa-right-left','Flip'],['fit','fa-expand','Fit']].map(([o,i,t])=>`<button data-a="imt" data-o="${o}" title="${t}"><i class="fa-solid ${i}"></i></button>`).join('');
  $('#vwb').appendChild(d)};
const vw0=A.vweb;A.vweb=async function(el){await vw0(el);if(!S.pf.htmlDevBar||!$('#vwb iframe'))return;
  const d=document.createElement('div');d.className='hwt';
  d.innerHTML=[['375px','fa-mobile-screen','Phone'],['768px','fa-list','Tablet'],['100%','fa-expand','Desktop']].map(([w,i,t])=>`<button data-a="hw" data-w="${w}" title="${t}"><i class="fa-solid ${i}"></i> ${t}</button>`).join('');
  $('#vwb').appendChild(d)};
const LK=p=>`<label class="s-isub" style="display:flex;gap:8px;align-items:center;margin-top:6px"><input type="checkbox" ${p.lk?'checked':''} onchange="S.pf.lk=this.checked?1:0;save();ap();rs()"> Link all three (one value)</label>`+(p.lk?'':[['ct','Tabs'],['ch','App bar'],['cp','Path bar']].map(([k,n])=>`<div class="blab" style="margin-top:6px">${n}</div><select class="inp" onchange="S.pf.${k}=this.value;save();ap()">${[['def','Theme default'],['0','Sharp 0'],['8','Soft 8'],['16','Round 16'],['28','Pill 28']].map(([v,l])=>`<option value="${v}"${p[k]==v?' selected':''}>${l}</option>`).join('')}</select>`).join(''));
function tha2(){const p=S.pf,b=document.body,st=document.documentElement.style;let any=0;
  b.classList.toggle('lay-b',p.lay=='b');b.classList.toggle('lay-c',p.lay=='c');
  [['rt','ct'],['rh','ch'],['rp','cp']].forEach(([n,k])=>{const v=p.lk?'def':p[k];if(v!='def'){st.setProperty('--'+n,v+'px');any=1}else st.removeProperty('--'+n)});
  if(any)b.classList.add('cr')}

/* ---------- v12: Tools, Home Screen, Glass Dock ---------- */
S.cur='files';S.prev='files';S.inst={};
const TN={photos:'Photos',audio:'Audio',apk:'APK Manager'},PH_A=['Resize','Stitch','OCR','Split'],PHD=['drPhoto_Output','drPhoto_Stitched','drPhoto_OCR','drPhoto_SplitGroup'],PHX=['jpg','png','pdf','pptx','html','gif','mp4'];
const AF=['MP3','AAC','M4A','OPUS','OGG','WAV','FLAC'],AM=[['CBR','ABR','VBR'],['CBR','VBR'],['CBR','VBR'],['CBR','ABR','VBR'],['ABR','VBR'],0,0],BRS=[96,128,192,256,320],VQ=[110,190,250];
const TPS={photos:{sc:0,act:0,w:'1080',h:'1080',rm:0,pc:0,hex:'#ffffff',ord:0,lay:2,per:'0',fmt:0,spd:1,ocr:0,spl:0},audio:{fmt:0,mode:0,br:1,sr:0,ch:0,ts:'',te:'',eq:0,dep:0},apk:{scope:'sdcard',all:0,grant:0,unin:0,user:0,inst:'com.android.vending'}};
S.apkSel=new Set();

function dockUI(){$$('#dock .dk,#sb [data-d]').forEach(b=>b.classList.toggle('on',b.dataset.d==S.cur));const act=$('#dock .dk.on');if(act)act.scrollIntoView({inline:'center',block:'nearest',behavior:'smooth'})}
(()=>{const dk=$('#dock');if(!dk)return;dk.addEventListener('wheel',e=>{if(Math.abs(e.deltaY)>Math.abs(e.deltaX)){e.preventDefault();dk.scrollLeft+=e.deltaY}},{passive:false})})();
function goDest(d){
  if(d==='users')return openUsersPanel();
  if(d==='apps')return openAppsPanel();
  if(d==='system')return openSystemPanel();
  const was=S.cur;side(0);sheet(false);dvCloseAll();
  if(d=='settings'&&was!='settings')S.prev=was;
  $('#sp').classList.toggle('on',d=='settings');
  if(TN[d])tpOpen(d);else{$('#tp').classList.remove('on','apk-mode','apk-selmode');$('#apk-sel-tb').classList.remove('on');$('#tp-ph').style.display='';S.apkSel.clear()}
  $('#history-panel').classList.remove('on');syncPanels();
  if(d=='files'&&was=='files')nav(S.pf.def||'/sdcard');
  S.cur=d;dockUI();saveState();
}
/* ---------- tool file lists: real scans from the server ---------- */
const TSC={photos:{key:'',items:[]},audio:{key:'',items:[]},apk:{key:'',items:[]}};
const phImgs=()=>TSC.photos.items,auFiles=()=>TSC.audio.items,apkList=()=>TSC.apk.items;
const apkAct=a=>{const s=a&&a.package&&S.apkSt?S.apkSt[a.package]:null;if(!s)return 'Install';const iv=+s.version_code||0,fv=+a.version_code||0;return fv>iv?'Update':fv==iv?'Reinstall':'Downgrade'};
let _scanSeq=0;
async function apkMeta(){
  const items=TSC.apk.items,info={};
  for(let i=0;i<items.length;i+=50){const j=await api.apkInfo(items.slice(i,i+50).map(e=>e.path));Object.assign(info,j.info)}
  items.forEach(e=>{e.apk=info[e.path]||null});
  try{const s=await api.call('GET','/api/apk/state');S.apkSt=s.installed;S.inst={};Object.keys(s.installed).forEach(k=>S.inst[k]=s.installed[k].installer||'unknown')}
  catch(e){S.apkSt=null;S.inst={}}
}
async function tpScan(t,force){
  const kind=t=='photos'?'image':t=='audio'?'audio':'apk';
  const root=t=='apk'&&TPS.apk.scope=='sdcard'?'/sdcard':S.p;
  const scope=t=='photos'?TPS.photos.sc:t=='audio'?0:(TPS.apk.scope=='folder'?0:2);
  const key=root+'|'+scope+'|'+kind;if(!force&&TSC[t].key==key)return;
  const seq=++_scanSeq;TSC[t].key=key;
  if(t=='apk'&&S.cur=='apk'){const c=$('#tpc');if(c)c.innerHTML='<div style="padding:12px"><div class="sk" style="height:64px;margin-bottom:6px"></div>'.repeat(6)+'</div>'}
  try{
    const j=await api.scan(root,kind,scope);if(seq!=_scanSeq)return;
    TSC[t].items=j.items.map(e=>prep({...e,dir:dn(e.path)}));
    if(t=='apk'){
      const valid=new Set(TSC.apk.items.map(e=>e.path));
      S.apkSel=new Set([...S.apkSel].filter(p=>valid.has(p)));
      await apkMeta();
    }
    if(S.cur==t)tpr();
    if(j.truncated)toast('Showing the first '+j.items.length+' files',2400);
  }catch(e){if(seq==_scanSeq){TSC[t].items=[];TSC[t].key='';if(S.cur==t)tpr();toast(e.message,3500)}}
}
const tSg=(t,k,L)=>`<div class="seg-row w">${L.map((n,i)=>`<button class="seg-btn${TPS[t][k]==i?' active':''}" data-a="tp" data-t="${t}" data-k="${k}" data-v="${i}">${n}</button>`).join('')}</div>`;
const tFl=(l,h)=>`<div class="bfld"><div class="blab">${l}</div>${h}</div>`;
const tIp=(t,k,ph)=>`<input class="inp" style="margin:0" value="${esc(TPS[t][k])}" placeholder="${ph}" oninput="TPS.${t}.${k}=this.value" autocomplete="off" autocapitalize="off">`;
const tCk=(t,k,l)=>`<label class="rec"><input type="checkbox" ${TPS[t][k]?'checked':''} onchange="TPS.${t}.${k}=this.checked?1:0"> ${l}</label>`;
function tpHTML(t){const c=TPS[t];let h='';
  if(t=='photos'){const n=phImgs().length;
    h=`<div class="s-sec">Targets</div><div class="bcard"><div class="blab">Scope<span class="bp">${esc(S.p)} · ${n} image${n==1?'':'s'}</span></div>${tSg(t,'sc',['Current folder','Subfolders','Both'])}</div><div class="s-sec">Action</div><div class="bcard">${tSg(t,'act',PH_A)}`;
    if(c.act==0)h+=tFl('Size (px)',`<div style="display:flex;gap:6px">${tIp(t,'w','Width')}${tIp(t,'h','Height')}</div>`)+tFl('Mode',tSg(t,'rm',['Smart Crop','Fit & Pad','Force Stretch']))+(c.rm==1?tFl('Pad color',tSg(t,'pc',['White','Black','Hex'])+(c.pc==2?`<div style="margin-top:6px">${tIp(t,'hex','#RRGGBB')}</div>`:'')):'');
    if(c.act==1)h+=tFl('Order',tSg(t,'ord',['Name','Date']))+tFl('Layout',tSg(t,'lay',['Horizontal','Vertical','Auto grid']))+tFl('Images per output (0 = all)',tIp(t,'per','0'))+tFl('Output',tSg(t,'fmt',['JPEG','PNG','PDF','PPTX','HTML','GIF','MP4']))+(c.fmt>4?tFl('Speed',tSg(t,'spd',['Slow 1000 ms','Normal 300 ms'])):'');
    if(c.act==2)h+=tFl('Output',tSg(t,'ocr',['Merge into one TXT','One TXT per image']))+'<div class="bhint">Languages: Arabic + English</div>';
    if(c.act==3)h+=tFl('Order',tSg(t,'spl',['Normal','Reverse']))+'<div class="bhint">Each image is cut in half (tall: top/bottom, wide: right/left). Output: drPhoto_SplitGroup/&lt;image&gt;/1, 2</div>';
    h+='</div>'}
  if(t=='audio'){const l=auFiles(),ml=AM[c.fmt];if(ml)c.mode=Math.min(c.mode,ml.length-1);const vb=ml&&ml[c.mode]=='VBR';if(vb)c.br=Math.min(c.br,2);
    h=`<div class="s-sec">Source</div><div class="bcard">${l.length?l.slice(0,6).map(e=>`<div class="brow"><i class="fa-solid ${e.t=='audio'?'fa-music ca':'fa-film cv'}"></i> ${esc(e.n)} <span class="bp">${hs(e.b)}</span></div>`).join('')+(l.length>6?`<div class="bnote">+${l.length-6} more</div>`:''):'<div class="bnote">No audio files in this folder. Open Files and go to one that has music.</div>'}</div><div class="s-sec">Convert audio</div><div class="bcard">`+
    tFl('Format',tSg(t,'fmt',AF))+(ml?tFl('Mode',tSg(t,'mode',ml))+tFl(vb?'Quality':'Bitrate (kbps)',tSg(t,'br',vb?['Low','Mid','High']:BRS.map(String))):tFl('Bit depth',tSg(t,'dep',c.fmt==5?['Auto','16','24','32']:['Auto','16','24'])))+
    tFl('Sample rate (Hz)',tSg(t,'sr',['Auto','22050','44100','48000']))+tFl('Channels',tSg(t,'ch',['Auto','Mono','Stereo']))+tFl('Trim',`<div style="display:flex;gap:6px">${tIp(t,'ts','Start 00:00:00')}${tIp(t,'te','End (empty = none)')}</div>`)+tFl('Equalizer',tSg(t,'eq',['None','High sound','Low sound']))+'</div>'}
  if(t=='apk'){
    const l=apkList(),sc=TPS.apk.scope||'sdcard',rootLbl=sc=='sdcard'?'/sdcard':S.p;
    h=`<div class="hist-filters" id="apk-filters">`+
      [['sdcard','fa-mobile-screen','Device (/sdcard)'],['folder','fa-folder','Current folder'],['sub','fa-folder-tree','Subfolders']].map(([v,ic,lbl])=>`<button class="fchip${sc==v?' active':''}" data-a="apkscope" data-v="${v}"><i class="fa-solid ${ic}"></i> ${lbl}</button>`).join('')+
    `</div><div style="padding:10px 10px 0">`+
    `<div class="apk-count-bar"><span>${esc(rootLbl)}</span><span>${l.length} app${l.length==1?'':'s'}</span></div>`+
    (l.length?l.map((e,i)=>{
      const a=e.apk||{},ins=S.inst[a.package||e.n],sel=S.apkSel.has(e.path),act=apkAct(a);
      return`<div class="apk-row${sel?' sel':''}" data-a="apkrow" data-i="${i}">`+
        `<input type="checkbox" class="cbx" ${sel?'checked':''} data-a="apksel" data-i="${i}">`+
        `<span class="apic" data-a="apksel" data-i="${i}" title="Select"><i class="fa-brands fa-android"></i>${S.pf.appic?`<img alt="" loading="lazy" decoding="async" fetchpriority="low" src="/api/appicon?path=${enc(e.path)}&m=${e.m}&b=${e.b}&v=${S.tv}" onload="this.classList.add('ok')" onerror="this.remove()">`:''}<span class="chk"><i class="fa-solid fa-check"></i></span></span>`+
        `<div class="apk-info"><div class="s-itl" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(a.app_name||e.n)}</div>`+
        `<div class="s-isub" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(e.n)}${a.version_name?' · v'+esc(a.version_name):''} · ${hs(e.b)}</div>`+
        (ins?`<div class="s-isub" style="color:var(--accent);font-size:.66rem">Installed · ${esc(ins)}</div>`:'')+
        `</div><span class="apk-badge${act=='Update'?' upd':''}">${act}</span></div>`;
    }).join(''):`<div class="hist-empty"><i class="fa-brands fa-android fa-3x" style="color:var(--border)"></i><p>No APK files found in ${esc(rootLbl)}</p></div>`)+
    `</div>`;
  }
  return h}
function tpFoot(t){const c=TPS[t];
  if(t=='photos'){const n=phImgs().length;return`<span class="bs">${n} image${n==1?'':'s'} staged</span><button class="btn btn-a" data-a="tprun">Run ${PH_A[c.act]}</button>`}
  if(t=='audio'){const n=auFiles().length;return`<span class="bs">${n} file${n==1?'':'s'} in ${esc(S.p)}</span><button class="btn btn-a" data-a="tprun">Convert</button>`}
  const n=apkList().length;return`<span class="bs">${n} app file${n==1?'':'s'} · root install</span><button class="btn btn-a" data-a="tprun">Install all</button>`}
function apkSelUI(){
  const bar=$('#apk-sel-tb'),ph=$('#tp-ph'),cnt=$('#apk-sel-cnt'),tp=$('#tp'),rb=$('#apk-ref-btn');
  const isApk=S.cur=='apk';
  tp.classList.toggle('apk-mode',isApk);
  if(rb)rb.style.display=isApk?'':'none';
  if(!isApk){bar.classList.remove('on');ph.style.display='';tp.classList.remove('apk-selmode');return}
  const n=S.apkSel.size;
  tp.classList.toggle('apk-selmode',n>0);
  if(n>0){bar.classList.add('on');ph.style.display='none';cnt.textContent=n+' selected'}
  else{bar.classList.remove('on');ph.style.display=''}
}
function tpr(){const t=S.cur;if(!TN[t])return;const y=$('#tpc').scrollTop;$('#tpt').textContent=TN[t];$('#tpc').innerHTML=tpHTML(t);$('#tpf').innerHTML=t=='apk'?'':tpFoot(t);apkSelUI();$('#tpc').scrollTop=y}
function tpOpen(t){S.cur=t;tpr();$('#tp').classList.add('on');syncPanels();tpScan(t,1)}

async function phRun(){
  const c=TPS.photos,a=c.act,im=phImgs();
  if(!im.length)return toast('No images found in this scope',2600);
  if(a==0&&!(+c.w>0&&+c.h>0))return toast('Enter a width and height in pixels',2600);
  try{
    const j=await api.start('/api/photos',{paths:im.map(e=>e.path),dir:S.p,act:a,w:c.w,h:c.h,rm:c.rm,pc:c.pc,hex:c.hex,ord:c.ord,lay:c.lay,per:c.per,fmt:c.fmt,spd:c.spd,ocr:c.ocr,spl:c.spl});
    await reload();loadInfo();tpr();
    toast(`${PH_A[a]} done · ${j.done} output${j.done==1?'':'s'} in ${j.name}`,3200);
  }catch(e){toast(e.message,5200)}
}

function auRun(){const c=TPS.audio,l=auFiles();if(!l.length)return toast('No audio files here',2400);
  const ml=AM[c.fmt],vb=ml&&ml[c.mode]=='VBR',q=ml?(vb?['Low','Mid','High'][c.br]:BRS[c.br]+'k'):['Auto','16-bit','24-bit','32-bit'][c.dep];
  const sm=`${AF[c.fmt]} · ${ml?ml[c.mode]+' ':''}${q} · ${['Auto','22050','44100','48000'][c.sr]} Hz · ${['Auto','Mono','Stereo'][c.ch]}${c.ts||c.te?' · trim '+(c.ts||'0')+' to '+(c.te||'end'):''} · EQ ${['None','High sound','Low sound'][c.eq]}`;
  dlg('Convert audio',`<div class="s-isub" style="margin-bottom:6px">${l.length} file${l.length>1?'s':''} will be converted</div><div class="rn" style="color:var(--text);max-height:none">${esc(sm)}</div>`,'Convert',()=>auGo(l,sm))}
async function auGo(l,sm){
  const c=TPS.audio,ml=AM[c.fmt];
  const body={paths:l.map(e=>e.path),fmt:AF[c.fmt],mode:ml?ml[c.mode]:'',br:BRS[c.br],vq:['low','mid','high'][Math.min(c.br,2)],dep:['auto','16','24','32'][c.dep],sr:[0,22050,44100,48000][c.sr],ch:c.ch,ts:String(c.ts||'').trim(),te:String(c.te||'').trim(),eq:c.eq};
  try{
    const j=await api.start('/api/audio',body);
    await reload();loadInfo();tpr();
    toast(`Audio finished: ${j.done} file${j.done==1?'':'s'} converted`+(j.failed&&j.failed.length?` · ${j.failed.length} failed: ${j.failed[0].error}`:''),4200);
  }catch(e){toast(e.message,5200)}
}

async function apkInst(l){
  const c=TPS.apk,inst=c.inst.trim()||'com.android.vending';if(!l.length)return;
  try{
    const j=await api.start('/api/apk/install',{paths:l.map(e=>e.path),all:!!c.all,grant:!!c.grant,unin:!!c.unin,user:['0','all','current'][c.user],inst});
    await apkMeta();tpr();
    const bad=j.failed||[];
    toast(bad.length?`Installed ${j.done} of ${l.length} · ${bad[0].error}`:l.length>1?`Installed ${l.length} apps · installer ${inst}`:`${j.items[0].name}: ${j.items[0].message} · installer ${inst}`,bad.length?6500:3200);
  }catch(e){toast(e.message,5200)}
}


/* ---------- APK Manager: Selection, Popup Actions, Options & Extract ---------- */
function apkSelItems(){return apkList().filter(e=>S.apkSel.has(e.path))}
function apkToggleSel(i){
  const e=apkList()[i];if(!e)return;
  S.apkSel.has(e.path)?S.apkSel.delete(e.path):S.apkSel.add(e.path);
  tpr();
}
function apkOpenOptsModal(onInstall){
  const c=TPS.apk;
  const h=`<div class="bfld" style="margin-top:0"><div class="blab">Install Options</div>`+
    `<label class="rec"><input type="checkbox" id="ak-all"${c.all?' checked':''}> All splits</label>`+
    `<label class="rec"><input type="checkbox" id="ak-grant"${c.grant?' checked':''}> Grant permissions</label>`+
    `<label class="rec"><input type="checkbox" id="ak-unin"${c.unin?' checked':''}> Uninstall first (deletes app data)</label>`+
    `</div><div class="bfld"><div class="blab">User</div><select class="inp" id="ak-user" style="margin:0">`+
    [['0','User 0 (default)'],['1','All users'],['2','Current user']].map(([v,l])=>`<option value="${v}"${c.user==+v?' selected':''}>${l}</option>`).join('')+
    `</select></div><div class="bfld"><div class="blab">Installer package</div><input class="inp" id="ak-inst" style="margin:0" value="${esc(c.inst||'com.android.vending')}"></div>`;
  dlg('Install Options',h,onInstall?'Install':'Save',()=>{
    c.all=$('#ak-all').checked?1:0;
    c.grant=$('#ak-grant').checked?1:0;
    c.unin=$('#ak-unin').checked?1:0;
    c.user=+$('#ak-user').value||0;
    c.inst=$('#ak-inst').value.trim()||'com.android.vending';
    if(onInstall)onInstall();else toast('Install options saved');
  });
}
function apkDelete(items){
  if(!items||!items.length)return;
  const run=async()=>{
    bar(1);
    try{
      const ps=items.map(e=>e.path);
      const j=await api.delete({paths:ps});
      const bad=new Set((j.failed||[]).map(f=>f.path));
      const ok=ps.filter(p=>!bad.has(p));
      ok.forEach(p=>S.apkSel.delete(p));
      TSC.apk.items=TSC.apk.items.filter(e=>!ok.includes(e.path));
      toast(`Deleted ${ok.length} APK${ok.length==1?'':'s'}`+(j.failed&&j.failed.length?' · '+j.failed[0].error:''),j.failed&&j.failed.length?5000:2600);
      tpr();reload();loadInfo();
    }catch(e){toast(e.message,4500)}
    finally{bar(0)}
  };
  if(!S.pf.confirmDel)return run();
  dlg('Delete APK',`Permanently delete ${items.length>1?items.length+' APK files':esc(items[0].n)}?`,'Delete',run,1);
}
/* Extract ZIP bytes in browser (supports STORED method 0 and DEFLATE method 8 via DecompressionStream) */
async function unzipEntriesClient(buf){
  const dv=new DataView(buf),u8=new Uint8Array(buf),td=new TextDecoder('utf-8');
  let eocd=-1;
  for(let i=buf.byteLength-22;i>=Math.max(0,buf.byteLength-65557);i--){
    if(dv.getUint32(i,true)===0x06054b50){eocd=i;break}
  }
  if(eocd<0)throw new Error('Invalid ZIP/APK archive');
  const total=dv.getUint16(eocd+10,true),cdOff=dv.getUint32(eocd+16,true);
  const files=[];let p=cdOff;
  for(let i=0;i<total;i++){
    if(dv.getUint32(p,true)!==0x02014b50)break;
    const method=dv.getUint16(p+10,true);
    const compSize=dv.getUint32(p+20,true);
    const nameLen=dv.getUint16(p+28,true);
    const extLen=dv.getUint16(p+30,true);
    const cmtLen=dv.getUint16(p+32,true);
    const lfhOff=dv.getUint32(p+42,true);
    const name=td.decode(u8.subarray(p+46,p+46+nameLen));
    p+=46+nameLen+extLen+cmtLen;
    if(name.endsWith('/'))continue;
    const ln=dv.getUint16(lfhOff+26,true),le=dv.getUint16(lfhOff+28,true);
    const dataStart=lfhOff+30+ln+le;
    const comp=u8.subarray(dataStart,dataStart+compSize);
    let data;
    if(method===0)data=comp;
    else if(method===8){
      if(typeof DecompressionStream==='undefined')throw new Error('Browser does not support DecompressionStream');
      const ds=new DecompressionStream('deflate-raw');
      const w=ds.writable.getWriter();w.write(comp);w.close();
      data=new Uint8Array(await new Response(ds.readable).arrayBuffer());
    }else continue;
    files.push({name,data});
  }
  return files;
}
async function uploadSingleBlob(dir,name,u8){
  const hdrs={'X-FV':'1','X-FV-Auto':S.pf.automount?'1':'0','X-FV-Ovl':S.pf.ovl?'1':'0'};
  const body=new Blob([u8]);
  let r=await fetch('/api/fs/upload?dir='+enc(dir)+'&name='+enc(name)+'&overwrite=1',{method:'POST',credentials:'same-origin',headers:hdrs,body});
  if(r.status===404){
    r=await fetch('/api/upload?dir='+enc(dir)+'&name='+enc(name),{method:'POST',credentials:'same-origin',headers:hdrs,body});
  }
  if(!r.ok)throw new Error('Upload failed for '+name+' (HTTP '+r.status+')');
}
async function apkExtract(e){
  const a=e.apk||{};
  const rawName=a.app_name||bn(e.path).replace(/\.(apk|apks|apkm|xapk|xpk|apkx)$/i,'');
  const appName=sanitizeName(rawName,false)||'Extracted_APK';
  const tmpName='.fv_apk_tmp_'+Date.now();
  const tmpDir=jp('/sdcard',tmpName);
  const extractDir=jp(tmpDir,appName);
  const zipName=appName+'.zip';
  const card=$('#upc');
  card.classList.add('on');$('#upn').textContent='Extracting '+appName+'…';$('#upp').textContent='10%';$('#upb').style.width='10%';
  bar(1);
  try{
    // 1. Create tmp folder
    await api.mkdir({dir:'/sdcard',name:tmpName});
    // 2. Copy APK into tmp folder
    $('#upn').textContent='Copying APK to tmp…';$('#upp').textContent='20%';$('#upb').style.width='20%';
    await api.transfer({paths:[e.path],dest:tmpDir},false);
    const copiedPath=jp(tmpDir,bn(e.path));
    // 3. Rename copy to .zip
    $('#upn').textContent='Renaming copy to .zip…';$('#upp').textContent='30%';$('#upb').style.width='30%';
    const rn=await api.rename({path:copiedPath,new_name:zipName});
    const zipPath=rn.path||jp(tmpDir,zipName);
    const zipBase=bn(zipPath);

    // 4. Try server extraction without pre-creating an empty folder that could collide
    $('#upn').textContent='Extracting archive…';$('#upp').textContent='45%';$('#upb').style.width='45%';
    let finalSrc='';
    let serverOk=false;
    let zr=null;
    try{
      zr=await api.start('/api/fs/zip-extract',{path:zipPath});
      serverOk=true;
    }catch(err){
      if(err.status!==404&&!/404|not found|unexpected/i.test(err.message))throw err;
    }

    if(serverOk){
      // Inspect what the server actually extracted
      const isZip=x=>bn(x.path)===zipBase;
      let tmpList=[];
      try{tmpList=((await api.list(tmpDir)).items||[]).filter(x=>!isZip(x))}catch(_){}

      // If the server reported an output directory outside tmpDir, inspect it too
      const outHint=zr&&(zr.dest||zr.dir||zr.out||zr.path);
      if(!tmpList.length&&outHint&&cleanP(outHint)!==cleanP(tmpDir)&&cleanP(outHint)!==cleanP(zipPath)){
        try{
          const oi=await api.list(outHint);
          if((oi.items||[]).length){
            finalSrc=outHint;
          }
        }catch(_){}
      }

      if(!finalSrc&&tmpList.length){
        if(tmpList.length===1&&tmpList[0].d){
          const only=tmpList[0];
          const inner=(await api.list(only.path).catch(()=>({items:[]}))).items||[];
          if(inner.length){
            if(bn(only.path)!==appName){
              const rr=await api.rename({path:only.path,new_name:appName}).catch(()=>null);
              finalSrc=(rr&&rr.path)||only.path;
            }else{
              finalSrc=only.path;
            }
          }
        }else{
          // Server extracted loose files/folders directly into tmpDir -> group into extractDir
          try{await api.mkdir({dir:tmpDir,name:appName})}catch(_){}
          const movePaths=tmpList.filter(x=>cleanP(x.path)!==cleanP(extractDir)).map(x=>x.path);
          if(movePaths.length){
            await api.transfer({paths:movePaths,dest:extractDir},true);
          }
          const check=(await api.list(extractDir).catch(()=>({items:[]}))).items||[];
          if(check.length)finalSrc=extractDir;
        }
      }
    }

    // 5. Fallback: extract inside browser if server endpoint is missing OR left nothing inside tmpDir
    if(!finalSrc){
      $('#upn').textContent='Extracting in browser…';$('#upp').textContent='50%';$('#upb').style.width='50%';
      try{await api.mkdir({dir:tmpDir,name:appName})}catch(_){}
      const resp=await fetch('/api/dl?path='+enc(zipPath),{credentials:'same-origin'});
      if(!resp.ok)throw new Error('Could not read '+zipName);
      const buf=await resp.arrayBuffer();
      const entries=await unzipEntriesClient(buf);
      if(!entries.length)throw new Error('Archive has no extractable files');
      const mkCache=new Set([extractDir]);
      const ensureDir=async d=>{
        if(mkCache.has(d))return;
        const par=dn(d);
        if(par&&par!=='/'&&par!==d)await ensureDir(par);
        try{await api.mkdir({dir:par,name:bn(d)})}catch(_){}
        mkCache.add(d);
      };
      for(let i=0;i<entries.length;i++){
        const ent=entries[i];
        const parts=ent.name.replace(/^\/+/, '').split('/').filter(Boolean);
        const fname=parts.pop();
        if(!fname)continue;
        const targetDir=parts.length?jp(extractDir,parts.join('/')):extractDir;
        await ensureDir(targetDir);
        await uploadSingleBlob(targetDir,fname,ent.data);
        const pct=50+Math.round(((i+1)/entries.length)*35);
        $('#upn').textContent=`Extracting ${i+1}/${entries.length}`;$('#upp').textContent=pct+'%';$('#upb').style.width=pct+'%';
      }
      finalSrc=extractDir;
    }

    // 6. Pick a non-colliding folder name in /sdcard (so an older folder never swallows or hides contents)
    let destName=bn(finalSrc)||appName;
    try{
      const rootItems=((await api.list('/sdcard')).items||[]);
      const existing=rootItems.find(x=>x.n===destName);
      if(existing){
        let n=2;
        const names=new Set(rootItems.map(x=>x.n));
        while(names.has(`${appName}_${n}`))n++;
        const nextName=`${appName}_${n}`;
        const rr=await api.rename({path:finalSrc,new_name:nextName});
        finalSrc=rr.path||jp(dn(finalSrc),nextName);
        destName=nextName;
      }
    }catch(_){}

    // 7. Move extracted folder to /sdcard
    $('#upn').textContent='Moving folder to /sdcard…';$('#upp').textContent='90%';$('#upb').style.width='90%';
    await api.transfer({paths:[finalSrc],dest:'/sdcard'},true);

    // 8. Delete tmp folder
    $('#upn').textContent='Cleaning up tmp…';$('#upp').textContent='96%';$('#upb').style.width='96%';
    await api.delete({paths:[tmpDir]});

    toast(`Extracted to /sdcard/${destName}`,3600);
    logHistory(jp('/sdcard',destName),destName,true,'created',0);
    reload();
  }catch(err){
    try{await api.delete({paths:[tmpDir]})}catch(_){}
    toast('Extract failed: '+err.message,5200);
  }finally{
    card.classList.remove('on');$('#upb').style.width='0';bar(0);
  }
}
function openApkModal(i){
  const e=apkList()[i];if(!e)return;
  const a=e.apk||{},ins=S.inst[a.package||e.n],act=apkAct(a);
  const body=`<div class="apk-modal-head">`+
    apIc(e)+
    `<div style="min-width:0"><div style="font-weight:800;font-size:.98rem;word-break:break-word">${esc(a.app_name||e.n)}</div>`+
    `<div class="s-isub">${a.package?esc(a.package)+' · ':''}${a.version_name?'v'+esc(a.version_name)+' · ':''}${hs(e.b)}</div>`+
    (ins?`<div class="s-isub" style="color:var(--accent)">Installed · installer ${esc(ins)}</div>`:'')+
    `</div></div>`+
    `<div class="hist-path" style="margin-bottom:10px;white-space:normal;word-break:break-all">${esc(e.path)}</div>`+
    `<div class="apk-acts">`+
      `<button class="apk-act-btn primary" data-a="apkm_inst" data-i="${i}"><i class="fa-brands fa-android"></i> ${act}</button>`+
      `<button class="apk-act-btn" data-a="apkm_goto" data-i="${i}"><i class="fa-solid fa-folder-open"></i> Go to folder</button>`+
      `<button class="apk-act-btn" data-a="apkm_dl" data-i="${i}"><i class="fa-solid fa-download"></i> Download</button>`+
      `<button class="apk-act-btn" data-a="apkm_ext" data-i="${i}"><i class="fa-solid fa-file-zipper"></i> Extract</button>`+
      `<button class="apk-act-btn" data-a="apkopts"><i class="fa-solid fa-sliders"></i> Options</button>`+
      `<button class="apk-act-btn danger" style="grid-column:1/-1" data-a="apkm_del" data-i="${i}"><i class="fa-solid fa-trash"></i> Delete</button>`+
    `</div>`;
  dlg('App Actions',body,'Close');
}

Object.assign(A,{
  dest:el=>goDest(el.dataset.d),sett:()=>goDest('settings'),
  sback:()=>goDest(S.prev&&S.prev!='settings'?S.prev:'files'),
  tback:()=>goDest(S.cur==S.pf.home?'files':S.pf.home),
  tp:el=>{TPS[el.dataset.t][el.dataset.k]=+el.dataset.v;saveState();tpr();if(el.dataset.t=='photos'&&el.dataset.k=='sc')tpScan('photos',1)},
  tprun:()=>S.cur=='photos'?phRun():S.cur=='audio'?auRun():apkInst(apkList()),
  apki:el=>openApkModal(+el.dataset.i),
  apkrow:(el,ev)=>{if(ev.target.closest('[data-a="apksel"]'))return;const i=+el.dataset.i;if(S.apkSel.size>0)return apkToggleSel(i);openApkModal(i)},
  apksel:(el,ev)=>{ev.stopPropagation();apkToggleSel(+el.dataset.i)},
  apkscope:el=>{TPS.apk.scope=el.dataset.v;S.apkSel.clear();tpScan('apk',1);tpr()},
  apkref:()=>{TSC.apk.key='';tpScan('apk',1)},
  apkselx:()=>{S.apkSel.clear();apkSelUI();tpr()},
  apkselall:()=>{const l=apkList();if(l.length&&l.every(e=>S.apkSel.has(e.path)))S.apkSel.clear();else l.forEach(e=>S.apkSel.add(e.path));tpr()},
  apkopts:()=>apkOpenOptsModal(),
  apkselinst:()=>{const items=apkSelItems();if(!items.length)return;apkInst(items)},
  apkseldl:()=>{const items=apkSelItems();if(!items.length)return;dl(items)},
  apkseldel:()=>apkDelete(apkSelItems()),
  apkm_inst:el=>{$('#dlg').classList.remove('on');apkInst([apkList()[+el.dataset.i]])},
  apkm_goto:el=>{$('#dlg').classList.remove('on');const e=apkList()[+el.dataset.i];if(e){goDest('files');nav(dn(e.path))}},
  apkm_dl:el=>{$('#dlg').classList.remove('on');const e=apkList()[+el.dataset.i];if(e)dl([e])},
  apkm_ext:el=>{$('#dlg').classList.remove('on');const e=apkList()[+el.dataset.i];if(e)apkExtract(e)},
  apkm_del:el=>{$('#dlg').classList.remove('on');const e=apkList()[+el.dataset.i];if(e)apkDelete([e])}
});
const seg0=A.seg;A.seg=el=>{seg0(el);const k=el.dataset.k,v=el.dataset.v;
  if(k=='nav')toast(v=='dock'?'Bottom dock on':'Side drawer on');
  if(k=='home')toast('Home screen: '+({files:'Files',photos:'Photos',audio:'Audio',apk:'APK Manager'}[v]))};

async function boot(){
  S.tabs=[{p:cleanP(S.pf.def||'/sdcard'),id:1}];S.tid=1;S.act=0;S.sk=null;
  ap();rs();chrome();skel();
  await loadInfo();
  await loadSettingsFile();
  ap();rs();chrome();
  const startTab=S.tabs[S.act]||S.tabs[0]||{p:cleanP(S.pf.def||'/sdcard'),id:1};
  await nav(startTab.p||S.pf.def||'/sdcard',1);
  const target=S._restoreCur||(S.pf.home&&S.pf.home!='files'?S.pf.home:'files');
  delete S._restoreCur;
  if(target&&target!=='files')goDest(target);
}

/* ---------- androidfs: archive banner, Verify, inode details ---------- */
const afsOf=p=>S.afs&&(p==S.afs||p.startsWith(S.afs+'/'))?S.afs:'';
const afsRootP=p=>!!S.afs&&dn(cleanP(p))==S.afs;
const chrome0=chrome;
chrome=function(){
  chrome0();let b=$('#afsb');
  if(!b){b=document.createElement('div');b.id='afsb';$('#bc').after(b)}
  const c=afsOf(S.p);b.style.display=c?'flex':'none';
  if(c)b.innerHTML=`<i class="fa-solid fa-box-archive"></i><span>${esc(bn(c))} · opened as archive · ${S.afsn||0} partitions · writable overlay</span><button data-a="afschk">Verify</button><button data-go="${esc(dn(c))}">Close</button>`;
};
A.afschk=async()=>{
  const c=afsOf(S.p);if(!c)return;
  bar(1);
  try{
    const j=await api.verify(c);let h='';
    for(const p of j.partitions){
      h+=`<b>${esc(p.name)}</b>: ${p.inodes} inodes, ${p.overlay} in overlay, ${p.problems.length?p.problems.length+' problem(s)':'all metadata match'}<br>`;
      p.problems.slice(0,8).forEach(x=>{h+=`<span style="color:var(--danger)">· ${esc(x)}</span><br>`});
      if(p.problems.length>8)h+=`<span class="s-isub">… and ${p.problems.length-8} more</span><br>`;
    }
    dlg('androidfs.bin · check',`<div class="rn" style="max-height:none;color:var(--text)">${h}</div>`,'OK',()=>{});
  }catch(e){toast(e.message,5200)}finally{bar(0)}
};
const info0=A.info;
A.info=()=>{info0();const it=S.ci;
  if(it&&it.ino!=null){const r=$('#dlg .rn');if(r)r.insertAdjacentHTML('beforeend',`<br><b>Inode</b> ${it.ino} (${it.ov?'overlay':'base image'})<br><b>Owner</b> uid ${esc(it.o)} · gid ${esc(it.g)}`)}};


/* ---------- Pull-to-Refresh & Auto-close Menu on Scroll ---------- */
(function(){
  const ind=$('#ptr-ind');
  const icon=ind?.querySelector('i');
  const label=ind?.querySelector('span');
  function attachPTR(container,onRefresh){
    if(!container||!ind)return;
    let startY=0,pulling=false,dy=0,busy=false;
    const THRESH=68;
    container.addEventListener('scroll',()=>{if(S.pf.autoCloseMenu)closeDD()},{passive:true});
    container.addEventListener('touchstart',e=>{
      if(!S.pf.ptr||busy||container.scrollTop>0||e.touches.length!==1){pulling=false;return}
      startY=e.touches[0].clientY;dy=0;pulling=true;
    },{passive:true});
    container.addEventListener('touchmove',e=>{
      if(!pulling||!S.pf.ptr)return;
      if(container.scrollTop>0){pulling=false;ind.classList.remove('show','ready');ind.style.transform='translate(-50%,-100%)';return}
      dy=e.touches[0].clientY-startY;
      if(dy<=8){ind.classList.remove('show','ready');ind.style.transform='translate(-50%,-100%)';return}
      const p=Math.min(dy*0.55,90);
      ind.classList.add('show');
      ind.style.transform=`translate(-50%,${Math.round(p-20)}px)`;
      const ready=dy>=THRESH;
      if(ready&&!ind.classList.contains('ready')&&S.pf.vibrate)navigator.vibrate?.(10);
      ind.classList.toggle('ready',ready);
      if(icon)icon.className='fa-solid '+(ready?'fa-arrow-up':'fa-arrow-down');
      if(label)label.textContent=ready?'Release to refresh':'Pull to refresh';
    },{passive:true});
    const end=async()=>{
      if(!pulling)return;pulling=false;
      if(dy>=THRESH&&S.pf.ptr&&!busy){
        busy=true;
        ind.classList.add('show','spin','ready');
        ind.style.transform='translate(-50%,14px)';
        if(icon)icon.className='fa-solid fa-rotate-right';
        if(label)label.textContent='Refreshing…';
        try{await onRefresh()}catch(err){}
        setTimeout(()=>{
          ind.classList.remove('show','spin','ready');
          ind.style.transform='translate(-50%,-100%)';
          busy=false;
        },380);
      }else{
        ind.classList.remove('show','ready');
        ind.style.transform='translate(-50%,-100%)';
      }
      dy=0;
    };
    container.addEventListener('touchend',end,{passive:true});
    container.addEventListener('touchcancel',end,{passive:true});
  }
  attachPTR($('#fc'),()=>refresh());
  attachPTR($('#hist-content'),()=>loadHistory());
  attachPTR($('#tpc'),()=>S.cur=='apk'?(TSC.apk.key='',tpScan('apk',1)):Promise.resolve());
  attachPTR($('#u-pc'),()=>loadUsers());
  attachPTR($('#ap-pc'),()=>loadApps(true));
  attachPTR($('#sy-pc'),()=>syTick());
})();


/* =====================================================================
   FileVault Device Suite: Users, Apps & Services, System & Telemetry
   Built natively with FileVault styles & all Helm.html API capabilities
   ===================================================================== */
const DV={
  sys:null,uid:0,android:true,
  timers:[],
  uTimer:null,
  apps:{kind:'all',q:'',items:[],byId:new Map(),view:[],sel:new Set(),selMap:{},selUid:null,users:[],seq:0,lt:0,tries:0,lchg:0},
  ptText:'',
  h:{cpu:[],mem:[],rx:[],tx:[]},lastNet:null,lastAct:0,partHtml:'',logRaw:'',logTimer:null,sysMounts:false
};
const dvClearTimers=()=>{DV.timers.forEach(t=>clearInterval(t));DV.timers=[];clearTimeout(DV.apps.lt);clearInterval(DV.logTimer);DV.logTimer=null};
const dvApi=async(method,url,body)=>{
  const opts={method,credentials:'same-origin',headers:{'X-FV':'1'}};
  if(body!==undefined){opts.headers['Content-Type']='application/json';opts.body=JSON.stringify(body)}
  const r=await fetch(url,opts);
  if(r.status===401){location.replace('/');throw new Error('Session expired. Enter the PIN again.')}
  let j={};try{j=await r.json()}catch(_){}
  if(!r.ok||j.ok===false){const e=new Error(j.error||j.detail||('Request failed (HTTP '+r.status+')'));e.status=r.status;e.data=j;throw e}
  return j;
};
const dvDur=t=>{t=Math.floor(+t||0);const d=Math.floor(t/86400),h=Math.floor(t%86400/3600),m=Math.floor(t%3600/60);return(d?d+'d ':'')+(h||d?h+'h ':'')+m+'m'};
const dvCloseAll=()=>{
  dvClearTimers();
  ['#users-panel','#apps-panel','#system-panel'].forEach(s=>{const e=$(s);if(e)e.classList.remove('on')});
  if(['users','apps','system'].includes(S.cur)){S.cur='files';dockUI()}
  syncPanels();
};
async function dvEnsureSys(){
  if(DV.sys)return DV.sys;
  try{DV.sys=await dvApi('GET','/api/system');DV.android=DV.sys.android!==false}
  catch(e){DV.sys={android:true,os:'Android',model:'Device',kernel:'',arch:'',python:'',root:'none',root_label:'Unknown',lan:'',port:'',state_dir:''};DV.android=true}
  return DV.sys;
}
function dvStartDownload(url,name){
  const a=document.createElement('a');a.href=url;a.download=name||'';a.rel='noopener';a.style.display='none';document.body.appendChild(a);a.click();a.remove();
}
function dvHue(s){let h=0;s=String(s||'');for(let i=0;i<s.length;i++)h=(31*h+s.charCodeAt(i))%360;return h}
function dvLetter(s){
  const g=/^(app|apps|android|mobile|free|pro|lite|client|main|ui)$/i;
  const p=String(s||'?').split('.').filter(Boolean);
  let w=p.length?p[p.length-1]:'?';
  for(let i=p.length-1;i>0;i--)if(!g.test(p[i])){w=p[i];break}
  return(w[0]||'?').toUpperCase();
}
function dvPickChoice(title,sub,opts){
  return new Promise(res=>{
    let done=false;const fin=v=>{if(done)return;done=true;res(v)};
    const h=`<div class="m-body" style="margin-bottom:10px">${esc(sub||'')}</div><div style="display:flex;flex-direction:column;gap:6px">`+
      opts.map(o=>`<button class="btn" data-dvpick="${esc(o.k)}" style="justify-content:flex-start;text-align:left;background:var(--surface2);color:var(--text);border:1px solid var(--border);padding:10px 12px;display:flex;align-items:center;gap:10px"><i class="fa-solid ${o.i||'fa-check'}" style="color:var(--accent);width:18px;text-align:center"></i><span><b>${esc(o.l)}</b>${o.h?`<br><small style="color:var(--text2);font-weight:400">${esc(o.h)}</small>`:''}</span></button>`).join('')+`</div>`;
    const db=$('#db');
    const onC=ev=>{const b=ev.target.closest('[data-dvpick]');if(b){db.removeEventListener('click',onC);_dlgCleanup=null;$('#dlg').classList.remove('on');fin(b.dataset.dvpick)}};
    const onClose=()=>{db.removeEventListener('click',onC);fin(null)};
    dlg(title,h,'Cancel',onClose,0,onClose);
    db.addEventListener('click',onC);
  });
}

/* ---------- USERS ---------- */
async function openUsersPanel(){
  side(0);sheet(false);dvCloseAll();
  await dvEnsureSys();
  $('#sp').classList.remove('on');$('#tp').classList.remove('on','apk-mode','apk-selmode');$('#apk-sel-tb').classList.remove('on');$('#tp-ph').style.display='';S.apkSel.clear();$('#history-panel').classList.remove('on');S.cur='users';$('#users-panel').classList.add('on');syncPanels();dockUI();
  await loadUsers();
  DV.timers.push(setInterval(()=>{if(!document.hidden&&$('#users-panel').classList.contains('on'))loadUsers()},8000));
}
async function loadUsers(){
  const box=$('#u-cards'),sum=$('#u-sum');if(!box)return;
  if(!box.children.length)box.innerHTML='<div class="sk" style="height:140px"></div>'.repeat(3);
  try{
    const t=await dvApi('GET','/api/users');
    const e=DV.android;
    sum.textContent=`${t.users.length} ${e?'user':'account'}${t.users.length===1?'':'s'}, ${t.users.filter(u=>u.running).length} active${t.max_users?' · limit '+t.max_users:''}`;
    box.innerHTML=t.users.map(u=>{
      const flags=Array.isArray(u.flags)?u.flags.map(String):u.flags?['flags 0x'+Number(u.flags).toString(16)]:[];
      return`<article class="fv-card" data-ucard="${u.id}">
        <div class="fv-uhead">
          <div class="fv-uav">${esc((u.name||'?')[0].toUpperCase())}</div>
          <div class="fv-uinfo">
            <div class="fv-uname">${esc(u.name)}</div>
            <div class="fv-usub">${e?'User':'UID'} ${u.id}${u.current?' · foreground':''}</div>
          </div>
          <span class="fv-pill${u.running?' ok':''}"><i></i>${u.running?'Active':'Inactive'}</span>
        </div>
        <div class="fv-tags">${flags.map(f=>`<span class="fv-tag">${esc(f)}</span>`).join('')}${u.procs?`<span class="fv-tag">${u.procs} procs</span>`:''}</div>
        <div class="fv-acts">
          ${u.running
            ?`<button class="btn bad" data-a="u_act" data-op="stop" data-u="${u.id}"${u.id===0||u.current?' disabled':''} title="${u.id===0?'Owner cannot be stopped':u.current?'Switch to another user first':'Stop'}"><i class="fa-solid fa-stop"></i>Stop</button>`
            :`<button class="btn pri" data-a="u_act" data-op="start" data-u="${u.id}"><i class="fa-solid fa-play"></i>Start</button>`}
          ${e&&!u.current?`<button class="btn" data-a="u_act" data-op="switch" data-u="${u.id}"><i class="fa-solid fa-right-left"></i>Switch</button>`:''}
          <button class="btn" data-a="u_act" data-op="inspect" data-u="${u.id}"><i class="fa-solid fa-circle-info"></i>Inspect</button>
          <button class="btn" data-a="u_act" data-op="files" data-u="${u.id}"><i class="fa-solid fa-folder"></i>Files</button>
          ${e?`<button class="btn" data-a="u_act" data-op="apps" data-u="${u.id}"><i class="fa-solid fa-border-all"></i>Apps</button>`:''}
          ${u.id===0||u.current?'':`<button class="btn bad" data-a="u_act" data-op="remove" data-u="${u.id}" data-n="${esc(u.name)}"><i class="fa-solid fa-trash"></i>Remove</button>`}
        </div>
      </article>`;
    }).join('');
  }catch(err){
    sum.textContent=err.message;
    box.innerHTML=`<div class="fv-card" style="grid-column:1/-1;text-align:center;padding:24px"><b style="color:var(--danger)">Could not load users</b><span class="s-isub">${esc(err.message)}</span><button class="btn btn-a" style="align-self:center;margin-top:6px" data-a="u_ref">Retry</button></div>`;
  }
}
async function uAct(el){
  const id=+el.dataset.u,op=el.dataset.op;
  if(op==='apps'){DV.uid=id;return openAppsPanel()}
  if(op==='files'){
    try{const r=await dvApi('GET',`/api/users/${id}/roots`);if(r.roots&&r.roots[0]){dvCloseAll();nav(r.roots[0].path)}}
    catch(e){toast(e.message,4000)}
    return;
  }
  if(op==='inspect'){
    bar(1);
    try{
      const a=await dvApi('GET',`/api/users/${id}/info`);
      const h=`<dl class="fv-kv">${(a.summary||[]).map(([k,v])=>`<dt>${esc(k)}</dt><dd>${esc(v)}</dd>`).join('')}</dl>`+
        (a.details?`<pre class="fv-log" style="margin-top:10px;max-height:180px">${esc(a.details)}</pre>`:'')+
        `<div class="s-sec" style="margin:12px 0 6px">Storage roots</div><div class="fv-acts">`+
        (a.roots||[]).map(r=>`<button class="btn" data-a="u_root" data-p="${esc(r.path)}"${r.exists===false?' disabled':''}>${esc(r.label)}</button>`).join('')+`</div>`;
      dlg((DV.android?'User ':'UID ')+a.uid,h,'Close');
    }catch(e){toast(e.message,4200)}
    finally{bar(0)}
    return;
  }
  if(op==='switch'){
    el.disabled=true;toast('Switching…');
    try{await dvApi('POST',`/api/users/${id}/switch`);toast('Switched user')}
    catch(e){toast(e.message,4200)}
    return loadUsers();
  }
  if(op==='start'||op==='stop'){
    const go=async()=>{
      el.disabled=true;toast((op==='start'?'Starting':'Stopping')+'…');
      try{await dvApi('POST',`/api/users/${id}/${op}`);toast('Done')}
      catch(e){toast(e.message,4200)}
      loadUsers();
    };
    if(op==='stop')return dlg('Stop this user?','Apps running under it will be closed.','Stop',go,1);
    return go();
  }
  if(op==='remove'){
    const nm=el.dataset.n||'';
    dlg('Remove '+nm+'?',`Permanently delete user ${id} with ALL its apps, files and data? Type <b>${id}</b> to confirm.<input class="inp" id="dv-uid-cfm" placeholder="${id}" inputmode="numeric">`,'Remove',async()=>{
      const v=$('#dv-uid-cfm')?.value.trim();
      if(v!==String(id))return toast('ID did not match. Nothing was removed.',3600);
      try{await dvApi('POST',`/api/users/${id}/remove`);toast('User removed');loadUsers()}
      catch(e){toast(e.message,4500)}
    },1);
  }
}
function addUserDialog(){
  const a=DV.android;
  const h=`<div class="bfld" style="margin-top:0"><div class="blab">${a?'Name':'Username'}</div><input class="inp" id="nu-name" maxlength="${a?60:32}" autocomplete="off" style="margin:0"></div>`+
    (a?`<div class="bfld"><div class="blab">Type</div><select class="inp" id="nu-kind" style="margin:0"><option value="standard">Standard</option><option value="restricted">Restricted</option><option value="guest">Guest</option></select></div><label class="rec" style="margin-top:8px"><input type="checkbox" id="nu-start" checked>Start after creating</label><div class="s-isub" id="nu-lim" style="margin-top:6px"></div>`:'<div class="s-isub" style="margin-top:8px">Creates a Linux account with a home folder (requires root).</div>');
  dlg('Add '+(a?'user':'account'),h,'Create',async()=>{
    const name=$('#nu-name')?.value.trim();if(!name)return toast('Enter a name');
    bar(1);
    try{
      const r=await dvApi('POST','/api/users/create',{name,kind:a?$('#nu-kind').value:'standard',start:a&&$('#nu-start').checked});
      toast(r.message||'User created',r.start_error?5000:3000);
      await loadUsers();
      if(r.id!=null){const c=$(`[data-ucard="${r.id}"]`);if(c){c.classList.add('flash');c.scrollIntoView({block:'center',behavior:'smooth'});setTimeout(()=>c.classList.remove('flash'),2500)}}
    }catch(e){toast(e.message,4800)}
    finally{bar(0)}
  });
  if(a)dvApi('GET','/api/users').then(r=>{
    const l=$('#nu-lim');if(!l||!r.max_users)return;
    const n=r.users.length;
    l.textContent=`${n} of ${r.max_users} users used.`+(n>=r.max_users?' Limit reached — Android may refuse a new user.':'');
    if(n>=r.max_users)l.style.color='var(--folder)';
  }).catch(()=>{});
}

/* ---------- APPS & SERVICES ---------- */
const AP_KINDS_AND=[['all','All'],['user','User'],['frozen','Frozen'],['unfrozen','Unfrozen'],['stopped','Stopped'],['installed','Installed'],['uninstalled','Uninstalled'],['running','Running']];
const AP_KINDS_SVC=[['all','All'],['running','Running'],['failed','Failed'],['inactive','Inactive']];
const AP_VERBS={uninstall:['Uninstall','Uninstalling'],disable:['Disable','Disabling'],enable:['Enable','Enabling'],stop:['Force stop','Stopping'],clear:['Clear data','Clearing data'],clearcache:['Clear cache','Clearing cache'],restore:['Restore','Restoring'],open:['Start','Starting']};
const AP_COL=new Intl.Collator(undefined,{sensitivity:'base',numeric:true});
const apTitle=t=>S.pf.appLabel==='pkg'?t.id:(t.label||t.id);
const apSub=t=>{const s=t.sub||'';return S.pf.appLabel==='both'&&t.label&&t.label!==t.id?t.id+(s?' · '+s:''):s};
const apKindOk=(k,t)=>{
  const inst=t.installed!==false;
  switch(k){
    case'all':return true;case'user':return inst&&!t.system;case'system':return inst&&!!t.system;
    case'frozen':case'disabled':case'inactive':return inst&&!!t.frozen;case'unfrozen':return inst&&!t.frozen;
    case'stopped':case'failed':return inst&&!!t.stopped;case'installed':return inst;case'uninstalled':return!inst;
    case'running':return inst&&!!t.running;default:return true;
  }
};
const apSelSave=()=>{const A=DV.apps;if(A.selUid==null)return;A.sel.size?A.selMap[A.selUid]=[...A.sel]:delete A.selMap[A.selUid]};
const apSelLoad=u=>{const A=DV.apps;A.selUid=u;A.sel=new Set(A.selMap[u]||[])};
const apUserLbl=()=>{const u=DV.apps.users.find(x=>x.id==DV.uid);return u?`${u.name} (${u.id})`:`User ${DV.uid}`};
function apDrawFilters(){
  const kinds=DV.android?AP_KINDS_AND:AP_KINDS_SVC;
  const f=$('#ap-filters');if(!f)return;
  f.innerHTML=kinds.map(([k,l])=>{
    const cnt=DV.apps.items.filter(t=>apKindOk(k,t)).length;
    return`<button class="fchip${DV.apps.kind===k?' active':''}" data-a="ap_flt" data-k="${k}">${esc(l)}${DV.apps.items.length?` (${cnt})`:''}</button>`;
  }).join('');
}
function apSelUI(){
  const A=DV.apps,n=A.sel.size,barEl=$('#ap-sel-tb'),ph=$('#ap-ph'),cnt=$('#ap-sel-cnt'),pn=$('#apps-panel');
  if(!barEl)return;
  pn.classList.toggle('apps-selmode',n>0);
  if(n>0){barEl.classList.add('on');ph.style.display='none';cnt.textContent=n+' selected'}
  else{barEl.classList.remove('on');ph.style.display=''}
}
function apDrawList(keepScroll){
  const A=DV.apps,el=$('#ap-list');if(!el)return;
  const st=keepScroll?$('#ap-pc').scrollTop:0,q=A.q.trim().toLowerCase();
  const arr=A.items.filter(t=>apKindOk(A.kind,t)&&(!q||t.id.toLowerCase().includes(q)||String(t.label||'').toLowerCase().includes(q)));
  arr.sort((a,b)=>AP_COL.compare(apTitle(a),apTitle(b))||(a.id<b.id?-1:1));
  A.view=arr;
  $('#ap-sum').textContent=`${apUserLbl()} · ${arr.length} shown`;
  apDrawFilters();apSelSave();apSelUI();
  if(!arr.length){el.innerHTML=`<div class="hist-empty"><i class="fa-solid fa-border-all fa-3x" style="color:var(--border)"></i><p>${A.items.length?'No apps match this filter':'No apps found'}</p></div>`;return}
  el.innerHTML=arr.map(t=>{
    const on=A.sel.has(t.id),title=apTitle(t),sub=apSub(t);
    const badges=(t.badges||[]).map(b=>`<span class="fv-tag${b==='disabled'||b==='failed'||b==='uninstalled'?' warn':b==='running'?' ok':''}">${esc(b)}</span>`).join('');
    return`<div class="fv-apps-row${on?' sel':''}${t.installed===false?' gone':''}" data-a="ap_row" data-id="${esc(t.id)}">
      <div class="fv-app-ic" data-a="ap_chk" data-id="${esc(t.id)}" style="background:hsl(${dvHue(t.id)} 45% 45%/.2);color:hsl(${dvHue(t.id)} 60% 65%)">
        <span>${esc(dvLetter(t.label||t.id))}</span>
        <img alt="" loading="lazy" decoding="async" src="${esc(t.icon||('/api/apps/icon?pkg='+enc(t.id)))}" onload="this.classList.add('ok')" onerror="this.remove()">
        <span class="chk"><i class="fa-solid fa-check"></i></span>
      </div>
      <div class="apk-info">
        <div class="s-itl" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(title)}</div>
        ${sub?`<div class="s-isub" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(sub)}</div>`:''}
      </div>
      <div class="fv-tags" style="justify-content:flex-end;flex-shrink:0">${badges}</div>
    </div>`;
  }).join('');
  if(keepScroll)$('#ap-pc').scrollTop=st;
}
function apPollLabels(){
  const A=DV.apps;clearTimeout(A.lt);A.tries=0;A.lchg=0;
  const step=async()=>{
    if(!$('#apps-panel').classList.contains('on'))return;
    const need=A.items.filter(t=>t.label==null).map(t=>t.id);
    if(!need.length){if(A.lchg&&S.pf.appLabel!=='pkg')apDrawList(true);return}
    let r;try{r=await dvApi('POST','/api/apps/labels',{ids:need.slice(0,1500)})}catch(_){return}
    if(!$('#apps-panel').classList.contains('on'))return;
    Object.keys(r.labels||{}).forEach(id=>{const t=A.byId.get(id);if(t&&t.label==null){t.label=r.labels[id];A.lchg++}});
    if(A.lchg&&S.pf.appLabel!=='pkg')apDrawList(true);
    if(r.pending>0&&++A.tries<300)A.lt=setTimeout(step,A.tries<15?1500:4000);
  };
  step();
}
async function loadApps(keep){
  const A=DV.apps,seq=++A.seq;clearTimeout(A.lt);
  if(!keep||!A.items.length)$('#ap-list').innerHTML='<div class="sk" style="height:56px;margin-bottom:5px"></div>'.repeat(7);
  try{
    const r=await dvApi('GET',`/api/apps?uid=${DV.uid}&kind=all&all=1&limit=0`);
    if(seq!==A.seq)return;
    A.items=r.items||[];A.byId=new Map(A.items.map(t=>[t.id,t]));
    A.sel=new Set([...A.sel].filter(id=>A.byId.has(id)));
    apDrawList(!!keep);apPollLabels();
  }catch(err){
    if(seq!==A.seq)return;
    $('#ap-list').innerHTML=`<div class="fv-card" style="text-align:center;padding:24px"><b style="color:var(--danger)">Could not load apps</b><span class="s-isub">${esc(err.message)}</span><button class="btn btn-a" style="align-self:center;margin-top:6px" data-a="ap_ref">Retry</button></div>`;
  }
}
async function openAppsPanel(){
  side(0);sheet(false);dvCloseAll();
  await dvEnsureSys();
  apSelSave();apSelLoad(DV.uid);
  $('#sp').classList.remove('on');$('#tp').classList.remove('on','apk-mode','apk-selmode');$('#apk-sel-tb').classList.remove('on');$('#tp-ph').style.display='';S.apkSel.clear();$('#history-panel').classList.remove('on');S.cur='apps';$('#apps-panel').classList.add('on');syncPanels();dockUI();
  apDrawFilters();
  if(DV.android){
    try{const r=await dvApi('GET','/api/users');DV.apps.users=r.users;if(!r.users.some(u=>u.id==DV.uid)){apSelSave();DV.uid=0;apSelLoad(0)}}catch(_){}
  }
  await loadApps(false);
}
async function apPickUser(){
  try{const r=await dvApi('GET','/api/users');DV.apps.users=r.users}catch(e){return toast(e.message,4000)}
  const h=`<div style="display:flex;flex-direction:column;gap:6px">`+DV.apps.users.map(u=>{
    const n=u.id==DV.uid?DV.apps.sel.size:(DV.apps.selMap[u.id]||[]).length;
    return`<button class="btn" data-apuser="${u.id}" style="justify-content:space-between;background:${u.id==DV.uid?'var(--dim)':'var(--surface2)'};color:var(--text);border:1px solid ${u.id==DV.uid?'var(--accent)':'var(--border)'};padding:10px 12px;display:flex;align-items:center"><span><b>${esc(u.name)}</b> <small style="color:var(--text2)">· ${u.id}</small>${n?` <span class="fv-tag ok">${n} sel</span>`:''}</span><span class="fv-pill${u.running?' ok':''}"><i></i>${u.running?'Active':'Inactive'}</span></button>`;
  }).join('')+`</div>`;
  const db=$('#db');
  const fn=ev=>{const b=ev.target.closest('[data-apuser]');if(!b)return;db.removeEventListener('click',fn);_dlgCleanup=null;$('#dlg').classList.remove('on');const nu=+b.dataset.apuser;if(nu===+DV.uid)return;apSelSave();DV.uid=nu;apSelLoad(nu);DV.apps.items=[];loadApps(false)};
  const onClose=()=>db.removeEventListener('click',fn);
  dlg('Choose user',h,'Close',onClose,0,onClose);
  db.addEventListener('click',fn);
}
async function apSheet(id){
  bar(1);
  try{
    const a=await dvApi('GET',`/api/apps/info?uid=${DV.uid}&id=${enc(id)}`);
    const t=DV.apps.byId.get(id);if(t&&t.label==null)t.label=a.label||'';
    const pk=S.pf.appLabel==='pkg',head=pk?a.title:(a.label||a.title),sub=pk?a.label:(a.label?a.title:'');
    const h=(sub?`<div class="s-isub" style="margin-bottom:8px">${esc(sub)}</div>`:'')+
      (a.protected?`<div class="fv-tag warn" style="margin-bottom:8px">Critical app</div>`:'')+
      `<dl class="fv-kv">${(a.rows||[]).map(r=>`<dt>${esc(r[0])}</dt><dd>${esc(r[1])}</dd>`).join('')}</dl>`+
      (a.paths&&a.paths.length?`<div class="s-sec" style="margin:12px 0 6px">Open in Files</div><div class="fv-acts">${a.paths.map(p=>`<button class="btn" data-apgo="${esc(p.path)}"><i class="fa-solid fa-folder-open"></i>${esc(p.label)}</button>`).join('')}</div>`:'')+
      (a.perms&&a.perms.length?`<div class="s-sec" style="margin:12px 0 6px">Permissions</div><div class="fv-tags">${a.perms.map(p=>`<span class="fv-tag${p.granted?' ok':''}">${esc(p.name)}: ${p.granted?'on':'off'}</span>`).join('')}</div>`:'')+
      `<div class="s-sec" style="margin:12px 0 6px">Actions</div><div class="fv-acts">${(a.actions||[]).map(x=>`<button class="btn${x.danger?' bad':''}" data-apact="${esc(x.key)}" data-cf="${esc(x.confirm||'')}">${esc(x.label)}</button>`).join('')}</div>`;
    const db=$('#db');
    const detach=()=>db.removeEventListener('click',fn);
    const fn=async ev=>{
      const g=ev.target.closest('[data-apgo]');if(g){detach();_dlgCleanup=null;$('#dlg').classList.remove('on');dvCloseAll();return nav(g.dataset.apgo)}
      const b=ev.target.closest('[data-apact]');if(!b)return;
      const act=b.dataset.apact;
      if(act==='install_other'){detach();_dlgCleanup=null;$('#dlg').classList.remove('on');return apInstallToUsers([id])}
      const run=async force=>{
        b.disabled=true;
        try{
          const res=await dvApi('POST','/api/apps/action',{uid:DV.uid,id,action:act,force});
          detach();_dlgCleanup=null;$('#dlg').classList.remove('on');
          toast(res.message||'Done',3000);loadApps(true);
        }catch(er){
          if(er.data&&er.data.protected){
            detach();_dlgCleanup=null;
            dlg('Critical app',`${esc(id)} is needed by the system or this panel. Continue anyway?`,'Continue',()=>run(true),1);
          }else{b.disabled=false;toast(er.message,4500)}
        }
      };
      if(b.dataset.cf){detach();_dlgCleanup=null;return dlg('Confirm',b.dataset.cf,'Continue',()=>run(false),1)}
      run(false);
    };
    dlg(head,h,'Close',detach,0,detach);
    db.addEventListener('click',fn);
  }catch(e){toast(e.message,4200)}
  finally{bar(0)}
}
async function apInstallToUsers(ids){
  if(!ids.length)return;
  let users;try{users=(await dvApi('GET','/api/users')).users;DV.apps.users=users}catch(e){return toast(e.message,4000)}
  const targets=users.filter(u=>u.id!=DV.uid);
  if(!targets.length)return toast('No other user exists. Create one in Users first.',3600);
  const h=`<div class="s-isub" style="margin-bottom:8px">${ids.length} app(s) from ${esc(apUserLbl())}</div>`+
    targets.map(u=>`<label class="fv-opt-row" style="margin-bottom:5px;cursor:pointer"><span><b>${esc(u.name)}</b> · ${u.id}${u.running?'':' (stopped)'}</span><input type="checkbox" data-iut="${u.id}"></label>`).join('')+
    `<label class="rec" style="margin-top:8px"><input type="checkbox" id="iut-data">Also copy app data (replaces target data)</label>`;
  dlg('Install to other users',h,'Install',async()=>{
    const sel=$$('[data-iut]').filter(x=>x.checked).map(x=>+x.dataset.iut);
    if(!sel.length)return toast('Choose at least one user');
    const cp=$('#iut-data').checked;
    bar(1);
    try{
      const r=await dvApi('POST','/api/apps/install-to-users',{ids,users:sel,from_uid:DV.uid,copy_data:cp});
      const ok=r.results.filter(x=>x.ok).length,bad=r.results.filter(x=>!x.ok);
      toast(`Install to users: ${ok} done`+(bad.length?` · ${bad.length} failed: ${bad[0].msg}`:''),bad.length?5000:3000);
      DV.apps.sel.clear();loadApps(true);
    }catch(e){toast(e.message,4500)}
    finally{bar(0)}
  });
}
async function apBulkPerms(ids){
  if(!ids.length)return;
  bar(1);
  let permsList=[];
  try{const r=await dvApi('GET',`/api/apps/permissions?id=${enc(ids[0])}&uid=${DV.uid}`);permsList=r.perms||[]}
  catch(e){bar(0);return toast('Could not load permissions: '+e.message,4000)}
  bar(0);
  const h=`<div style="max-height:52dvh;overflow-y:auto;display:flex;flex-direction:column;gap:5px">`+
    permsList.map(p=>`<label class="fv-opt-row" style="cursor:pointer"><span><b>${esc(p.name)}</b>${p.dangerous?' <span class="fv-tag warn">dangerous</span>':''}</span><input type="checkbox" data-bpp="${esc(p.name)}"${p.granted?' checked':''}></label>`).join('')+`</div>`;
  dlg(`Permissions (${ids.length} app${ids.length===1?'':'s'})`,h,'Apply',async()=>{
    const perms={};$$('[data-bpp]').forEach(x=>perms[x.dataset.bpp]=x.checked);
    bar(1);
    try{await dvApi('POST','/api/apps/bulk-permissions',{ids,perms,uid:DV.uid});toast('Permissions updated');DV.apps.sel.clear();loadApps(true)}
    catch(e){toast(e.message,4500)}
    finally{bar(0)}
  });
}
async function apBulkAction(act,btn){
  const ids=[...DV.apps.sel];if(!ids.length)return;
  if(act==='more'){
    const anyGone=ids.some(id=>(DV.apps.byId.get(id)||{}).installed===false);
    return menu(
      di('ap_bact','fa-shield-halved','Permissions','data-op="perm"')+
      di('ap_bact','fa-download','Export','data-op="export"')+
      di('ap_bact','fa-power-off','Status (Start/Stop)','data-op="status"')+
      di('ap_bact','fa-broom','Clear (Data/Cache)','data-op="clearmenu"')+
      di('ap_bact','fa-snowflake','Flag (Enable/Disable)','data-op="flag"')+
      (anyGone?di('ap_bact','fa-rotate-left','Restore for user','data-op="restore"'):'')+
      sep+di('ap_selall','fa-check-double','Select all'),
      btn
    );
  }
  if(act==='perm')return apBulkPerms(ids);
  if(act==='export'){
    const fm=await dvPickChoice('Export',`Export ${ids.length} app(s) as`,[
      {k:'apk',l:'APK',h:'Main apk file',i:'fa-box'},
      {k:'xpk',l:'XPK',h:'XAPK bundle with manifest and icon',i:'fa-file-zipper'},
      {k:'apks',l:'APKS',h:'All split parts in one zip',i:'fa-file-zipper'},
      {k:'icons',l:'Icons',h:'App icon images',i:'fa-image'}
    ]);
    if(!fm)return;
    const where=await dvPickChoice('Save to',`Where should ${fm.toUpperCase()} file(s) go?`,[
      {k:'internal',l:'Internal storage',h:`Saved in /sdcard/Helm/${fm}`,i:'fa-mobile-screen'},
      {k:'download',l:'Browser download',h:'Download directly',i:'fa-download'}
    ]);
    if(!where)return;
    bar(1);
    try{
      const r=await dvApi('POST','/api/apps/export',{pkgs:ids,formats:[fm],dest:where});
      if(where==='internal')toast(`Saved ${r.saved} file(s) to ${r.folder}`,3600);
      else{dvStartDownload('/api/apps/export-get?token='+enc(r.token),r.name);toast(`Download started (${hs(r.size||0)})`,3000)}
    }catch(e){toast(e.message,4500)}
    finally{bar(0)}
    return;
  }
  if(act==='status'){const c=await dvPickChoice('Status',`${ids.length} app(s)`,[{k:'open',l:'Running (Start)',i:'fa-play'},{k:'stop',l:'Stopped (Force stop)',i:'fa-stop'}]);return c&&apBulkAction(c)}
  if(act==='clearmenu'){const c=await dvPickChoice('Clear',`${ids.length} app(s)`,[{k:'clear',l:'Clear Data',i:'fa-trash'},{k:'clearcache',l:'Clear Cache',i:'fa-broom'}]);return c&&apBulkAction(c)}
  if(act==='flag'){const c=await dvPickChoice('Flag',`${ids.length} app(s)`,[{k:'enable',l:'Enable',i:'fa-check'},{k:'disable',l:'Disable (Freeze)',i:'fa-snowflake'}]);return c&&apBulkAction(c)}
  const v=AP_VERBS[act];if(!v)return;
  const run=async()=>{
    bar(1);
    try{
      const r=await dvApi('POST','/api/apps/bulk-action',{ids,uid:DV.uid,action:act});
      const ok=r.results.filter(x=>x.ok).length,bad=r.results.filter(x=>!x.ok);
      toast(`${v[0]}: ${ok} done`+(bad.length?` · ${bad.length} skipped: ${bad[0].msg}`:''),bad.length?5000:3000);
      DV.apps.sel.clear();loadApps(true);
    }catch(e){toast(e.message,4500)}
    finally{bar(0)}
  };
  if(['uninstall','clear','disable'].includes(act)&&S.pf.confirmDel)return dlg(`${v[0]} ${ids.length} app(s)?`,esc(ids.slice(0,5).join(', ')+(ids.length>5?'…':'')),v[0],run,1);
  run();
}
function apParsePkgs(t){
  const ok=[],bad=[],seen=new Set();
  String(t||'').split(/[\s,;]+/).forEach(w=>{
    w=w.trim().replace(/^package:/i,'');if(!w)return;
    if(!/^(android|[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)+)$/.test(w)){bad.push(w);return}
    if(seen.has(w))return;seen.add(w);ok.push(w);
  });
  return{ok,bad};
}
function apOpenTool(){
  if(!DV.android)return toast('Package tool requires an Android device');
  const h=`<div class="s-isub" style="margin-bottom:8px">One package name per line (e.g. com.android.chrome)</div>`+
    `<textarea class="fv-pkg-ta" id="pt-ta" placeholder="com.android.chrome&#10;com.google.android.youtube">${esc(DV.ptText)}</textarea>`+
    `<div class="fv-acts" style="margin-top:8px"><button class="btn" id="pt-usesel"${DV.apps.sel.size?'':' disabled'}>Use selected (${DV.apps.sel.size})</button></div>`;
  dlg('Package Tool',h,'Check & Continue',async()=>{
    DV.ptText=$('#pt-ta').value;
    const p=apParsePkgs(DV.ptText);
    if(!p.ok.length)return toast('Enter at least one valid package name');
    bar(1);
    try{
      const chk=await dvApi('POST','/api/apps/check',{pkgs:p.ok});
      apToolOptions(chk);
    }catch(e){toast(e.message,4500)}
    finally{bar(0)}
  });
  setTimeout(()=>{const b=$('#pt-usesel');if(b)b.onclick=()=>{const ta=$('#pt-ta');ta.value=(ta.value.trim()?ta.value.trim()+'\n':'')+[...DV.apps.sel].join('\n');DV.ptText=ta.value}},30);
}
function apToolOptions(chk){
  const found=(chk.items||[]).filter(x=>x.found).map(x=>x.pkg);
  const miss=(chk.items||[]).filter(x=>!x.found).map(x=>x.pkg);
  const users=chk.users||[];
  if(!found.length)return toast('None of these packages exist on this device',3600);
  const acts=[['restore','Restore'],['clearcache','Clear cache'],['clear','Clear data'],['enable','Enable'],['disable','Disable'],['uninstall','Uninstall']];
  const h=`<div class="s-isub" style="margin-bottom:8px">${found.length} found${miss.length?' · '+miss.length+' not found':''}</div>`+
    `<div style="max-height:46dvh;overflow-y:auto">`+
    acts.map(([a,l])=>`<label class="fv-opt-row" style="margin-bottom:5px;cursor:pointer"><b>${l}</b><input type="checkbox" data-pta="${a}"></label>`).join('')+
    `<div class="s-sec" style="margin:10px 0 6px">Target users</div>`+
    users.map(u=>`<label class="fv-opt-row" style="margin-bottom:5px;cursor:pointer"><span>${esc(u.name)} (${u.id})</span><input type="checkbox" data-ptu="${u.id}"${u.id==DV.uid?' checked':''}></label>`).join('')+
    `<label class="rec" style="margin-top:8px"><input type="checkbox" id="pt-force">Include critical apps (dangerous)</label></div>`;
  dlg('Run Package Tool',h,'Run',async()=>{
    const selActs=$$('[data-pta]').filter(x=>x.checked).map(x=>x.dataset.pta);
    const selUsers=$$('[data-ptu]').filter(x=>x.checked).map(x=>+x.dataset.ptu);
    const force=$('#pt-force').checked;
    if(!selActs.length||!selUsers.length)return toast('Select at least one action and one user');
    const steps=selActs.map(action=>({action,users:selUsers}));
    const rows=[];
    bar(1);
    for(const pkg of found){
      try{const r=await dvApi('POST','/api/apps/tool',{pkg,steps,force});(r.results||[]).forEach(x=>rows.push({pkg,ok:x.ok,skip:!!x.skip,msg:`${x.action} · user ${x.uid}: ${x.msg}`}))}
      catch(e){rows.push({pkg,ok:false,msg:e.message})}
    }
    bar(0);
    const ok=rows.filter(r=>r.ok).length,bad=rows.filter(r=>!r.ok&&!r.skip).length;
    dlg('Package Tool Report',`<div class="s-isub" style="margin-bottom:8px">${ok} OK · ${bad} failed</div><div class="fv-rep">${rows.map(r=>`<div class="fv-rep-row"><span class="fv-pill ${r.ok?'ok':r.skip?'warn':'bad'}"><i></i>${r.ok?'OK':r.skip?'Skip':'Fail'}</span><span><b>${esc(r.pkg)}</b><br><small style="color:var(--text2)">${esc(r.msg)}</small></span></div>`).join('')}</div>`,'Close');
    loadApps(true);
  });
}

/* ---------- SYSTEM & TELEMETRY ---------- */
function sySpark(cv,arr,max,col,keep){
  if(!cv)return;
  const k=devicePixelRatio||1;
  if(!keep){cv.width=Math.max(10,cv.clientWidth*k);cv.height=Math.max(10,cv.clientHeight*k)}
  const w=cv.width,h=cv.height,g=cv.getContext('2d');
  if(!keep)g.clearRect(0,0,w,h);
  if(arr.length<2)return;
  const m=max||1.15*Math.max(1,...arr),x0=w-(arr.length-1)/59*w;
  g.beginPath();arr.forEach((v,i)=>{const x=i/59*w+x0,y=h-2-v/m*(h-6);i?g.lineTo(x,y):g.moveTo(x,y)});
  g.strokeStyle=col;g.lineWidth=2*k;g.lineJoin='round';g.stroke();
  if(!keep){g.lineTo(w,h);g.lineTo(x0,h);g.closePath();g.globalAlpha=.16;g.fillStyle=col;g.fill();g.globalAlpha=1}
}
async function openSystemPanel(){
  side(0);sheet(false);dvCloseAll();
  const s=await dvEnsureSys();
  DV.h={cpu:[],mem:[],rx:[],tx:[]};DV.lastNet=null;DV.lastAct=0;DV.partHtml='';
  $('#sy-info').innerHTML=
    `<dt>System</dt><dd>${esc(s.os||'')}</dd>`+
    `<dt>Model</dt><dd>${esc(s.model||'')}</dd>`+
    `<dt>Kernel</dt><dd>${esc(s.kernel||'')} (${esc(s.arch||'')})</dd>`+
    `<dt>Python</dt><dd>${esc(s.python||'')}</dd>`+
    `<dt>Root</dt><dd>${esc(s.root_label||s.root||'')}</dd>`+
    `<dt>Network</dt><dd>${esc(s.lan||'')}${s.port?':'+s.port:''}</dd>`+
    `<dt>State dir</dt><dd>${esc(s.state_dir||'')}</dd>`+
    `<dt>Users</dt><dd><button class="fchip" data-a="dv_users" id="sy-ku" style="padding:3px 9px;font-size:.7rem">…</button></dd>`+
    `<dt>${s.android===false?'Services':'Apps'}</dt><dd><button class="fchip" data-a="dv_apps" id="sy-ka" style="padding:3px 9px;font-size:.7rem">…</button></dd>`;
  $('#sp').classList.remove('on');$('#tp').classList.remove('on','apk-mode','apk-selmode');$('#apk-sel-tb').classList.remove('on');$('#tp-ph').style.display='';S.apkSel.clear();$('#history-panel').classList.remove('on');S.cur='system';$('#system-panel').classList.add('on');syncPanels();dockUI();
  syTick();syPollAct();
  DV.timers.push(setInterval(()=>{if(!document.hidden&&$('#system-panel').classList.contains('on'))syTick()},2000));
  DV.timers.push(setInterval(()=>{if(!document.hidden&&$('#system-panel').classList.contains('on'))syPollAct()},3000));
}
async function syTick(){
  let t;try{t=await dvApi('GET','/api/telemetry'+(DV.sysMounts?'?show_system=1':''))}catch(_){return}
  if(!$('#system-panel').classList.contains('on'))return;
  const push=(a,v)=>{a.push(v);if(a.length>60)a.shift()};
  if(t.cpu!=null){push(DV.h.cpu,t.cpu);$('#sy-cpu').textContent=t.cpu.toFixed(0)+'%'}
  else if(t.load){push(DV.h.cpu,Math.min(100,t.load[0]/(t.cores||1)*100));$('#sy-cpu').textContent=t.load.map(v=>v.toFixed(2)).join(' ')}
  if(t.mem){const u=t.mem.total-t.mem.avail;push(DV.h.mem,u/t.mem.total*100);$('#sy-mem').textContent=hs(u)+' / '+hs(t.mem.total)}
  if(t.net){if(DV.lastNet){const dt=t.t-DV.lastNet.t||1;push(DV.h.rx,Math.max(0,(t.net.rx-DV.lastNet.rx)/dt));push(DV.h.tx,Math.max(0,(t.net.tx-DV.lastNet.tx)/dt));$('#sy-net').textContent=hs(DV.h.rx[DV.h.rx.length-1])+'/s · '+hs(DV.h.tx[DV.h.tx.length-1])+'/s'}DV.lastNet={...t.net,t:t.t}}
  const b=t.battery;
  $('#sy-bat').textContent=b?`${b.pct}%${b.status?' '+b.status.toLowerCase():''}${b.temp!=null?', '+b.temp.toFixed(1)+'°C':''}`:'No battery';
  $('#sy-up').textContent=t.uptime!=null?'Up '+dvDur(t.uptime):'';
  const cs=getComputedStyle(document.body),acc=cs.getPropertyValue('--accent').trim()||'#3FB950',blu=cs.getPropertyValue('--blue').trim()||'#58A6FF',mut=cs.getPropertyValue('--text2').trim()||'#8B949E';
  sySpark($('#sy-ccpu'),DV.h.cpu,100,acc,false);
  sySpark($('#sy-cmem'),DV.h.mem,100,blu,false);
  const netMax=1.15*Math.max(1,...DV.h.rx,...DV.h.tx);
  sySpark($('#sy-cnet'),DV.h.rx,netMax,acc,false);
  sySpark($('#sy-cnet'),DV.h.tx,netMax,mut,true);
  const ph=(t.parts||[]).length?t.parts.map(p=>{
    const pct=p.total?(p.used/p.total*100):0,mp=p.mount==='/storage/emulated'?'/sdcard':p.mount;
    return`<div class="fv-part" data-a="sy_part" data-p="${esc(mp)}"><div class="fv-part-h"><span>${esc(p.mount)}${p.fs&&p.fs!=='?'?' ('+esc(p.fs)+')':''}</span><small>${hs(p.used)} / ${hs(p.total)}</small></div><div class="meter"><i class="${pct>92?'crit':pct>78?'hot':''}" style="width:${pct.toFixed(1)}%"></i></div></div>`;
  }).join(''):'No readable partitions.';
  if(ph!==DV.partHtml){DV.partHtml=ph;$('#sy-parts').innerHTML=ph}
  if(t.users){const k=$('#sy-ku');if(k)k.textContent=`${t.users.total} · ${t.users.active} active`}
  if(t.apps){const k=$('#sy-ka');if(k)k.textContent=`${t.apps.running} running · ${t.apps.total} installed`}
}
async function syPollAct(){
  try{
    const r=await dvApi('GET','/api/activity?since='+DV.lastAct),f=$('#sy-feed');
    if(!f||!r.items||!r.items.length)return;
    if(!DV.lastAct)f.innerHTML='';
    r.items.forEach(it=>{
      DV.lastAct=Math.max(DV.lastAct,it.id);
      const d=document.createElement('div');d.className='fv-feed-row';
      d.innerHTML=`<span class="fv-feed-t">${new Date(it.ts*1000).toLocaleTimeString([],{hour12:false})}</span><span class="fv-feed-k${it.ok?'':' err'}">${esc(it.kind)}</span><span>${esc(it.msg)} <small style="color:var(--text2)">${esc(it.ip||'')}</small></span>`;
      f.prepend(d);
    });
    while(f.children.length>100)f.lastChild.remove();
  }catch(_){}
}
async function syRunDiag(){
  const d=$('#sy-diag');d.innerHTML='<span class="s-isub">Running checks…</span>';
  try{
    const r=await dvApi('GET','/api/diagnostics');
    d.innerHTML=(r.checks||[]).map(c=>`<div class="fv-diag-row"><span class="fv-pill ${c.ok?'ok':'bad'}"><i></i>${c.ok?'Pass':'Fail'}</span><b>${esc(c.name)}</b><span class="fv-diag-d">${esc(c.detail)}</span></div>`).join('');
  }catch(e){d.innerHTML=`<span style="color:var(--danger);font-size:.78rem">${esc(e.message)}</span>`}
}
async function syLoadLog(){
  const src=$('#sy-lsrc').value,q=$('#sy-lq').value.trim().toLowerCase(),out=$('#sy-logv');
  try{
    const r=await dvApi('GET',`/api/logs?source=${enc(src)}&lines=400`);
    DV.logRaw=r.text||'';
    out.textContent=(q?DV.logRaw.split('\n').filter(l=>l.toLowerCase().includes(q)).join('\n'):DV.logRaw)||'No lines.';
    out.scrollTop=out.scrollHeight;
  }catch(e){out.textContent='Error: '+e.message}
}

Object.assign(A,{
  dv_users:openUsersPanel,dv_apps:openAppsPanel,dv_sys:openSystemPanel,dv_close:dvCloseAll,
  u_ref:loadUsers,u_add:addUserDialog,u_act:uAct,u_root:el=>{$('#dlg').classList.remove('on');dvCloseAll();nav(el.dataset.p)},
  ap_ref:()=>loadApps(true),ap_user:apPickUser,ap_tool:apOpenTool,
  ap_flt:el=>{DV.apps.kind=el.dataset.k;saveState();apDrawList(false)},
  ap_sopen:()=>{const w=$('#ap-search-wrap'),on=w.classList.toggle('on');if(on)setTimeout(()=>$('#ap-search-inp')?.focus(),60);else{DV.apps.q='';$('#ap-search-inp').value='';apDrawList(false)}},
  ap_sclr:()=>{DV.apps.q='';$('#ap-search-inp').value='';$('#ap-search-wrap').classList.remove('on');apDrawList(false)},
  ap_chk:(el,ev)=>{ev.stopPropagation();const id=el.dataset.id;DV.apps.sel.has(id)?DV.apps.sel.delete(id):DV.apps.sel.add(id);apDrawList(true)},
  ap_row:(el,ev)=>{if(ev.target.closest('[data-a="ap_chk"]'))return;const id=el.dataset.id;if(DV.apps.sel.size>0){DV.apps.sel.has(id)?DV.apps.sel.delete(id):DV.apps.sel.add(id);return apDrawList(true)}apSheet(id)},
  ap_selx:()=>{DV.apps.sel.clear();apDrawList(true)},
  ap_selall:()=>{const v=DV.apps.view.map(t=>t.id);if(v.length&&v.every(id=>DV.apps.sel.has(id)))v.forEach(id=>DV.apps.sel.delete(id));else v.forEach(id=>DV.apps.sel.add(id));apDrawList(true)},
  ap_instto:()=>apInstallToUsers([...DV.apps.sel]),
  ap_uninst:()=>apBulkAction('uninstall'),
  ap_more:el=>apBulkAction('more',el),
  ap_bact:el=>apBulkAction(el.dataset.op),
  sy_ref:()=>{syTick();syPollAct()},sy_diag:syRunDiag,sy_log:syLoadLog,
  sy_part:el=>{dvCloseAll();nav(el.dataset.p)}
});

$('#ap-search-inp').addEventListener('input',e=>{DV.apps.q=e.target.value;apDrawList(false)});
$('#sy-sysm').addEventListener('change',e=>{DV.sysMounts=e.target.checked;DV.partHtml='';saveState();syTick()});
$('#sy-lq').addEventListener('input',()=>{const q=$('#sy-lq').value.trim().toLowerCase();$('#sy-logv').textContent=(q?DV.logRaw.split('\n').filter(l=>l.toLowerCase().includes(q)).join('\n'):DV.logRaw)||'No lines.'});
$('#sy-lsrc').addEventListener('change',syLoadLog);
$('#sy-llive').addEventListener('change',e=>{clearInterval(DV.logTimer);DV.logTimer=null;if(e.target.checked){syLoadLog();DV.logTimer=setInterval(()=>{if(!document.hidden&&$('#system-panel').classList.contains('on'))syLoadLog()},4000)}});

window.addEventListener('load',faCheck);
boot();
