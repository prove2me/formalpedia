-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_rotates_snapshot_and_retirement
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:57:49.197206+00:00
-- url     : https://prove2.me/submissions/5b3d1f5e-dd87-4ab5-9c1f-54dc5b284370

import Definitions.hex_8c.hex_59.Def_DynApproxIdx_Main_NativeRotationArenas
import Theorems.hex_a8.hex_e0.Thm_DynApproxIdx_Main_native_fifo_phase_launch
import Theorems.hex_5c.hex_6c.Thm_DynApproxIdx_Main_native_fifo_phase_launch_values

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
namespace Low
open LaunchImage
private def dest : BankInstr → Option ℕ
  | .core (.one d) | .core (.add d ..) | .core (.sub d ..) | .core (.mul d ..) | .core (.udiv d ..) | .count _ d => some d
  | _ => none
private theorem keepLine {w} (a : Image w) (i : BankInstr) (r : ℕ) (h : dest i ≠some r) : (execLine a i).mem r=a.mem r := by
  cases i with
  | core ins => cases ins <;> simp_all [dest,execLine,Image.write,ne_comm]
  | put b k x => cases k <;> rfl
  | _ => simp_all [dest,execLine,Image.write,ne_comm]
private theorem keepReg {w} (a : Image w) (ops : BankProgram) (r : ℕ) (h : ∀ i∈ops,dest i≠some r) : (execute a ops).mem r=a.mem r := by
  induction ops generalizing a with
  | nil => rfl
  | cons i l ih => change (execute (execLine a i) l).mem r=_;rw [ih _ (by aesop),keepLine _ _ _ (h _ (by simp))]
private noncomputable def pre {w} (a : Image w) (rotate : Bool) := if rotate then execute a rotateOps else a
private def constants (r : ℕ) := r∈([Reg.one,Reg.zero,Reg.two,Reg.five,Reg.seven,Reg.scale,Reg.k,Reg.treeScratch,Reg.workFactor,Reg.background,Reg.retired,Reg.rounds,3]:List ℕ)
private noncomputable def mbase {w} (a : Image w) (f : ℕ) := (execute a launchOps).write Reg.m (BitVec.ofNat w (2^Nat.clog 2 f))
private noncomputable def afterSeed {w} (a : Image w) (f s : ℕ) :=
  ((execute (mbase a f) seedOps).write Reg.logPower (BitVec.ofNat w (2^Nat.clog 2 s))).write Reg.logNow (BitVec.ofNat w (Nat.clog 2 s))
private noncomputable def post {w} (R : Program) (a : Image w) (bg ret : Fin 3) :=
  execute (LaunchImage.markFile (LaunchImage.markFile (execute a quotaOps) (workerMarks R) seededSnapshot.length) (sourceMarks R bg) R.length) (measureOps ret)
private theorem postLow {w} (R : Program) (a : Image w) (bg ret : Fin 3) (r : ℕ) (lo : r<128) (ne1 : r≠Reg.tmp) (ne2 : r≠Reg.sweepQuota) (ne3 : r≠Reg.workQuota) :
    (post R a bg ret).mem r=a.mem r := by
  have hw : ¬ workerMarks R≤r := by unfold workerMarks;omega
  have hs : ¬sourceMarks R bg≤r := by unfold sourceMarks;omega
  simp [post,execute,quotaOps,measureOps,execLine,inc,Image.write,LaunchImage.markFile,hw,hs,ne1,ne2,ne3]
private theorem afterRead {w} (a : Image w) (f s : ℕ) (r : ℕ)
    (skip : r∉([Reg.m,Reg.ptr,Reg.tmp,Reg.logNow,Reg.logPower]:List ℕ)) : (afterSeed a f s).mem r=(execute a launchOps).mem r := by
  have f1 : ∀i∈seedOps,dest i≠some r := by
    simp [seedOps,virtualWord,dest,copy,clear,ne_comm] at *;tauto
  have st:=keepReg (mbase a f) seedOps r f1
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at skip
  obtain ⟨nm,_,_,nn,np⟩:=skip
  unfold afterSeed
  simp only [Image.write,Function.update_of_ne nn,Function.update_of_ne np];rw [st];simp [mbase,Image.write,nm]
private theorem launchLow {w} (a : Image w) (r : ℕ) (skip : r∉([97,98,99,64,65,102,103,20,104,105,106,107,111]:List ℕ)) :
    (execute a launchOps).mem r=a.mem r := by
  apply keepReg
  simp [launchOps,dest,copy,clear,Reg.baseLength,Reg.snapCursor,Reg.snapLimit,Reg.head,Reg.tail,Reg.workReady,Reg.initReady,Reg.rawLeft,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,Reg.m,ne_comm] at *;tauto
end Low
private theorem planCount (n : ℕ) (edits : List Op) : (TextScan.editPlans n edits).length=edits.length :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons o os ih=>simp [TextScan.editPlans,ih]
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega


private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)

private theorem logCongr {w b size n : ℕ} {c d : Config w} {edits : List Op}
    (h : EditArray c b size n edits) (eq : ∀ i,inSpan b size i → d.mem i=c.mem i) : EditArray d b size n edits :=by
  obtain ⟨len,slots,tail⟩:=h
  refine ⟨len,?_,?_⟩
  · intro j f hj
    have bound:=List.getElem?_eq_some_iff.mp hj |>.1
    rw [planCount] at bound
    apply slotCongr (slots j f hj)
    intro i hi;exact eq i (by unfold inSpan at *;omega)
  · apply zeroCongr tail
    intro i hi;exact eq _ (by unfold inSpan at *;omega)
private theorem logEmpty {w b size n : ℕ} {c : Config w} (h : ZeroRange c b size) : EditArray c b size n []:=by
  refine ⟨by simp,?_,by simpa using h⟩
  intro j f nf;simp [TextScan.editPlans] at nf
private structure Geometry (w b : ℕ) (a : Layout) : Prop where
  total : 2*b=a.size
  size : 31 ≤ a.size
  lower (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : 31 ≤ j
  upper (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : j+a.size+4<2^(w-1)
  pr : scanApart a.previous a.size a.result a.size
  pf : scanApart a.previous a.size a.frozen a.size
  pa : scanApart a.previous a.size a.active a.size
  ps : scanApart a.previous a.size a.scratch a.size
  rf : scanApart a.result a.size a.frozen a.size
  ra : scanApart a.result a.size a.active a.size
  rs : scanApart a.result a.size a.scratch a.size
  fa : scanApart a.frozen a.size a.active a.size
  fs : scanApart a.frozen a.size a.scratch a.size
  as' : scanApart a.active a.size a.scratch a.size
private theorem geometry (w : ℕ) (swapped : Bool) (atLeast:11 ≤ w) : Geometry w (2^(w-6)) (physical w swapped) :=by
  let b:=2^(w-6)
  have split : 2*b=2^(w-5):=by rw [show w-5=(w-6)+1 by omega,pow_succ];exact Nat.mul_comm _ _
  have width : 2^(w-1)=16*(2^(w-5)):=by rw [show w-1=(w-5)+4 by omega,pow_add];norm_num;omega
  have large : 64 ≤ 2^(w-5):=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ w-5 by omega)
  cases swapped <;> constructor <;> simp only [physical,Bool.false_eq_true,if_false,if_true,scanApart] <;> intros
  all_goals try simp_all only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals omega
open LaunchImage
private def rotWrites : List ℕ:=[27,90,91,92,93,95,96]
private theorem rotating {w : ℕ} (u : Image w) (a : Layout) (f : ℕ) (zero:u.mem Reg.zero=0)
    (ptr:Pointers a u.mem) (count:u.mem Reg.openCount=BitVec.ofNat w f) :
    let x:=execute u rotateOps;Pointers a.rotate x.mem ∧ x.mem Reg.frozenCount=BitVec.ofNat w f ∧
      x.mem Reg.openCount=0 ∧ x.cells=u.cells ∧ ∀ r,r∉rotWrites → x.mem r=u.mem r:=by
  obtain ⟨old,dest,fr,open',scratch⟩:=ptr
  have keep (r : ℕ) (skip:r∉rotWrites):(execute u rotateOps).mem r=u.mem r:=by
    apply Low.keepReg;simp [rotWrites] at skip
    simp [rotateOps,swapRegs,copy,clear,Low.dest,Reg.oldText,Reg.nextText,Reg.frozenLog,Reg.openLog,Reg.frozenCount,Reg.openCount,Reg.scratch,ne_comm] at *;tauto
  refine ⟨?_,?_,?_,rfl,keep⟩
  · refine ⟨?_,?_,?_,?_,(keep _ (by decide)).trans scratch⟩
    all_goals simp [execute,rotateOps,swapRegs,copy,clear,execLine,Image.write,Reg.oldText,Reg.nextText,Reg.frozenLog,Reg.openLog,Reg.frozenCount,Reg.openCount,Reg.scratch,Reg.zero] at old dest fr open' zero ⊢;simp [zero,old,dest,fr,open',Layout.rotate]
  all_goals simp [execute,rotateOps,swapRegs,copy,clear,execLine,Image.write,Reg.oldText,Reg.nextText,Reg.frozenLog,Reg.openLog,Reg.frozenCount,Reg.openCount,Reg.scratch,Reg.zero] at zero count ⊢;simp [zero,count]
private theorem postLowFrame {w f s : ℕ} (R : Program) (u : Image w) (bg ret : Fin 3) (r : ℕ) (lo:r<128)
    (skip:r∉([20,24,25,64,65,97,98,99,100,102,103,104,105,106,107,110,111,112,113]:List ℕ)) :
    (result R true u f s bg ret).mem r=(execute u rotateOps).mem r:=by
  change (Low.post R (Low.afterSeed (execute u rotateOps) f s) bg ret).mem r=_
  simp at skip
  rw [Low.postLow _ _ _ _ _ lo (by simp [Reg.tmp];omega) (by simp [Reg.sweepQuota];omega) (by simp [Reg.workQuota];omega),
    Low.afterRead _ _ _ _ (by simp [Reg.m,Reg.ptr,Reg.tmp,Reg.logNow,Reg.logPower];tauto),Low.launchLow _ _ (by simp;tauto)]
private theorem sameKeys {w b : ℕ} (c d : BankConfig w) (f:∀i,d.cells (b,i)=c.cells (b,i)) : bankKeys d b=bankKeys c b:=by
  unfold bankKeys;congr 1;ext p;simp only [Finset.mem_filter,Finsupp.mem_support_iff]
  constructor <;>rintro ⟨nz,h⟩ <;> obtain ⟨j,i⟩:=p <;>change j=b at h <;>subst j <;>simp_all
private theorem emptyKeys {w b : ℕ} (d : BankConfig w) (h:∀i,d.cells (b,i)=0):(bankKeys d b).card=0:=by
  unfold bankKeys
  have empty:d.cells.support.filter (fun x=>x.1=b)=∅:=by
    apply Finset.filter_eq_empty_iff.mpr;rintro ⟨j,i⟩ m eq;change j=b at eq;subst j;exact (Finsupp.mem_support_iff.mp m) (h i)
  simp [empty]

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (swapped : Bool) (T : List ℕ) (edits : List Op) (s : ℕ) (bg ret : Fin 3) (wide:11 ≤ w) :
    let loc:=address R cap slice;let L:=program R cap slice;let a:=physical w swapped
    let n:=(edits.foldl (fun t o=>o.apply t) T).length;let q:=phaseLength s;let m:=(bankKeys u ret.val).card
    u.cpu.pc=loc .rotate → u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.mem Reg.two=2 → u.cpu.mem Reg.five=5 →
    u.cpu.mem Reg.seven=7 → u.cpu.mem Reg.workFactor=BitVec.ofNat w 131072 →
    u.cpu.mem Reg.scale=BitVec.ofNat w s → u.cpu.mem Reg.rounds=BitVec.ofNat w q → u.cpu.mem 3=BitVec.ofNat w n →
    u.cpu.mem Reg.background=BitVec.ofNat w bg.val → u.cpu.mem Reg.retired=BitVec.ofNat w ret.val →
    u.cpu.mem Reg.openCount=BitVec.ofNat w edits.length → Pointers a u.cpu.mem →
    n ≤ s → q<2^w → m<2^w → 2^Nat.clog 2 edits.length<2^(w-1) → 2^Nat.clog 2 s<2^(w-1) →
    Rebuilt a (workerView u 0) T → EditArray (workerView u 0) a.active a.size T.length edits → Confined a (workerView u 0) →
    (∀ i,u.cells (bg.val,i)=0) →
    ∃ t,t ≤ 400+R.length+5*(Nat.clog 2 edits.length+Nat.clog 2 s) ∧ let d:=bankRun L ω u t;
      d.cpu.pc=loc .waitInput ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      RotationState R a T edits s bg ret u d ∧ (∀ j ≤ t,(bankRun L ω u j).cells.support.card ≤ u.cells.support.card+10) ∧
      (∀ j<t,¬BankCompleted L (bankRun L ω u j)) ∧ (BankCompleted L d ↔ u.cpu.input=[]) :=by
  intro loc L a n q m pc one zero two five seven work scale rounds length background retired count ptr nS qW mW fW sW
    rebuilt editsIn confined empty
  let image:=LaunchImage.view u;let x:=execute image rotateOps
  obtain ⟨rot,fc,oc,cellKeep,regKeep⟩:=rotating image a edits.length zero ptr count
  have twoWide:2<2^(w-1):=by have four:4 ≤ 2^(w-1):=Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ w-1 by omega);omega
  obtain ⟨t,tMax,wait,inp,out,coins,im,peak,working,closed⟩:=native_fifo_phase_launch linked R cap slice w ω u true edits.length s bg ret pc one zero scale background retired count twoWide fW sW
  let d:=bankRun L ω u t;let e:=result R true image edits.length s bg ret
  have reg (j : ℕ):d.cpu.mem j=e.mem j:=congrArg (fun (y:Image w)=>y.mem j) im
  have cell (b j : ℕ):d.cells (b,j)=e.cells (b,j):=congrArg (fun (y:Image w)=>y.cells (b,j)) im
  have ct:x.bankCount ret.val=m:=by change ((x.cells.support.filter fun k=>k.1=ret.val).image Prod.snd).card=(_:_);rw [cellKeep];rfl
  obtain ⟨workQ,sweepQ,baseLen,cursor,slim,head,tail,wrk,init,raw,btag,bpos,blet,bpend,workerP,bgP,highRegs,allCells⟩:=
    native_fifo_phase_launch_values R w image true edits.length s n q bg ret ((regKeep _ (by decide)).trans one) ((regKeep _ (by decide)).trans zero)
      ((regKeep _ (by decide)).trans two) ((regKeep _ (by decide)).trans five) ((regKeep _ (by decide)).trans seven) ((regKeep _ (by decide)).trans work)
      ((regKeep _ (by decide)).trans rounds) fc ((regKeep _ (by decide)).trans scale) ((regKeep _ (by decide)).trans length) nS qW (ct▸mW)
  obtain ⟨oldP,newP,frP,actP,tmpP⟩:=rot
  let next:=a.rotate;let pow:=2^Nat.clog 2 edits.length
  let rows : List (ℕ×BitVec w):=[(20,7),(21,BitVec.ofNat w (7*pow)),(22,BitVec.ofNat w next.frozen),(23,BitVec.ofNat w next.scratch),
    (25,BitVec.ofNat w next.previous),(26,BitVec.ofNat w next.result),(27,BitVec.ofNat w (next.frozen+7*edits.length)),
    (28,BitVec.ofNat w (pow-edits.length)),(29,BitVec.ofNat w n),(30,5)]
  have rowsRead (i : ℕ) : d.cells (snapshotBank,i)=(rows.reverse.lookup i).getD (u.cells (snapshotBank,i)):=by
    have read:=allCells snapshotBank i
    rw [cell]
    change e.cells (snapshotBank,i)=(if snapshotBank=snapshotBank then _ else _) at read
    rw [if_pos rfl] at read
    change x.mem Reg.oldText=_ at oldP;change x.mem Reg.nextText=_ at newP;change x.mem Reg.frozenLog=_ at frP;change x.mem Reg.treeScratch=_ at tmpP
    change e.cells (snapshotBank,i)=(([(20,7),(21,BitVec.ofNat w (7*pow)),(22,x.mem Reg.frozenLog),(23,x.mem Reg.treeScratch),
      (25,x.mem Reg.oldText),(26,x.mem Reg.nextText),(27,x.mem Reg.frozenLog+BitVec.ofNat w (7*edits.length)),(28,BitVec.ofNat w (pow-edits.length)),(29,BitVec.ofNat w n),(30,5)] : List (ℕ×BitVec w)).reverse.lookup i).getD (x.cells (snapshotBank,i)) at read
    rw [oldP,newP,frP,tmpP,BitVec.ofNat_add_ofNat,cellKeep] at read;exact read
  have sameHigh (i : ℕ) (low:31 ≤ i):d.cells (snapshotBank,i)=u.cells (snapshotBank,i):=by
    have off (j : ℕ) (hj:j<31):(i==j)=false:=by simp [show i≠j by omega]
    rw [rowsRead];simp [rows,List.lookup,off 20 (by decide),off 21 (by decide),off 22 (by decide),off 23 (by decide),off 25 (by decide),off 26 (by decide),off 27 (by decide),off 28 (by decide),off 29 (by decide),off 30 (by decide)]
  have other (b : ℕ) (different:b≠snapshotBank) (i : ℕ):d.cells (b,i)=u.cells (b,i):=by
    have h:=allCells b i;rw [if_neg different] at h;change e.cells (b,i)=x.cells (b,i) at h
    rw [cellKeep] at h;exact (cell b i).trans h
  have zOther:∀ i,d.cells (bg.val,i)=0:=fun i=>(other _ (by change bg.val≠3;omega) i).trans (empty i)
  have inSeed:Seed next (workerView d 0) T edits:=by
    refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>change d.cells (_,_)=_ <;>rw [rowsRead] <;>rfl
  have g : Geometry w (2^(w-6)) a:=geometry w swapped wide
  have highSlot (p : ℕ) (hp:p∈[a.previous,a.result,a.frozen,a.active,a.scratch]) (i : ℕ) (h:inSpan p a.size i) :
      (workerView d 0).mem i=(workerView u 0).mem i:=sameHigh _ (by have lo:=g.lower p hp;exact le_trans lo h.1)
  obtain ⟨text,zPrev,zFr,zTmp⟩:=rebuilt
  have frozen:Frozen next (workerView d 0) T edits:=⟨slotCongr text (highSlot _ (by simp [next,Layout.rotate])),logCongr editsIn (highSlot _ (by simp [next,Layout.rotate])),
    zeroCongr zPrev (highSlot _ (by simp [next,Layout.rotate])),zeroCongr zTmp (highSlot _ (by simp [next,Layout.rotate]))⟩
  have newLog:EditArray (workerView d 0) next.active next.size n []:=logEmpty (zeroCongr zFr (highSlot _ (by simp [next,Layout.rotate])))
  have newConf:Confined next (workerView d 0):=fun i hi r p a' f s=>(sameHigh i hi).trans (confined i hi p r f a' s)
  have unchanged (r : ℕ) (lo:r<128) (free:r∉([20,24,25,64,65,97,98,99,100,102,103,104,105,106,107,110,111,112,113]:List ℕ)) :
      d.cpu.mem r=x.mem r:=(reg _).trans (postLowFrame R image bg ret r lo free)
  have ptr':Pointers next d.cpu.mem:=⟨(unchanged _ (by decide) (by decide)).trans oldP,(unchanged _ (by decide) (by decide)).trans newP,
    (unchanged _ (by decide) (by decide)).trans frP,(unchanged _ (by decide) (by decide)).trans actP,(unchanged _ (by decide) (by decide)).trans tmpP⟩
  refine ⟨t,tMax,wait,inp,out,coins,?_,peak,working,closed⟩
  refine ⟨ptr',inSeed,frozen,newLog,newConf,other,sameHigh,fun b hb=>sameKeys u d (other b hb),?_,zOther,emptyKeys d zOther,?_,?_,?_,?_,
    (unchanged _ (by decide) (by decide)).trans fc,(unchanged _ (by decide) (by decide)).trans oc,(reg _).trans workQ,?_,(reg _).trans baseLen,(reg _).trans cursor,(reg _).trans slim,
    (reg _).trans head,(reg _).trans tail,(reg _).trans wrk,(reg _).trans init,(reg _).trans raw,?_,(reg _).trans bpos,(reg _).trans blet,(reg _).trans bpend⟩
  · exact congrArg Finset.card (sameKeys u d (other ret.val (by change ret.val≠3;omega)))
  · intro j hj;exact (reg _).trans (workerP j hj)
  · intro j hj;exact (reg _).trans (bgP j hj)
  · intro r hr skip;simp [changedAtRotation] at skip
    exact (unchanged _ hr (by simp;tauto)).trans (regKeep _ (by simp [rotWrites];tauto))
  · intro r hr noW noB
    exact ((reg r).trans (highRegs r hr noW noB)).trans (regKeep r (by simp [rotWrites];omega))
  · change d.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q);rw [←ct];exact (reg _).trans sweepQ
  · exact ((reg _).trans btag).trans (regKeep _ (by decide))
