-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_phase_launch_values
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:34:21.481801+00:00
-- url     : https://prove2.me/submissions/5952b834-9e48-4186-a6da-e2f129466eb8

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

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
private theorem postWorker {w} (R : Program) (a : Image w) (bg ret : Fin 3) :
    (post R a bg ret).mem Reg.workQuota=(a.mem Reg.logNow+a.mem Reg.one)*a.mem Reg.workFactor := by
  have hw : ¬workerMarks R≤Reg.workQuota := by unfold workerMarks Reg.workQuota;omega
  have hs : ¬sourceMarks R bg≤Reg.workQuota := by unfold sourceMarks Reg.workQuota;omega
  simp [post,execute,quotaOps,measureOps,execLine,inc,Image.write,LaunchImage.markFile,hw,hs,Reg.workQuota,Reg.sweepQuota,Reg.tmp,Reg.workFactor]
private theorem postRet {w} (R : Program) (a : Image w) (bg ret : Fin 3) :
    (post R a bg ret).mem Reg.sweepQuota=BitVec.ofNat w (a.bankCount ret.val)/a.mem Reg.rounds+a.mem Reg.one := by
  have wk (r : ℕ) (lo:r<128) : ¬workerMarks R≤r := by unfold workerMarks;omega
  have so (r : ℕ) (lo:r<128) : ¬sourceMarks R bg≤r := by unfold sourceMarks;omega
  simp [post,execute,quotaOps,measureOps,execLine,inc,Image.write,Image.bankCount,LaunchImage.markFile,Reg.rounds,Reg.one,Reg.tmp,Reg.sweepQuota,Reg.workQuota,wk _ (by decide : 33<128),wk _ (by decide : 4<128),so _ (by decide : 33<128),so _ (by decide : 4<128)]
private theorem postMarks {w} (R : Program) (a : Image w) (bg ret : Fin 3) :
    (∀i<seededSnapshot.length,(post R a bg ret).mem (workerMarks R+i)=if i=0 then 0-1 else 0) ∧
    ∀i<R.length,(post R a bg ret).mem (sourceMarks R bg+i)=if i=0 then 0-1 else 0 := by
  have order : sourceMarks R bg+R.length≤workerMarks R := by unfold sourceMarks workerMarks;fin_cases bg <;> simp <;> omega
  have ws : 128≤workerMarks R := by unfold workerMarks;omega
  have ss : 128≤ sourceMarks R bg := by unfold sourceMarks;omega
  constructor <;> intro i hi
  · let r:=workerMarks R+i
    have bound:workerMarks R≤r ∧ r<workerMarks R+seededSnapshot.length := by dsimp [r];omega
    have none:¬(sourceMarks R bg≤r ∧ r<sourceMarks R bg+R.length) := by dsimp [r];omega
    change (post R a bg ret).mem r=_
    simp [post,execute,measureOps,execLine,inc,Image.write,LaunchImage.markFile,bound,none,show r≠Reg.tmp by change r≠24;omega,show r≠Reg.sweepQuota by change r≠110;omega,show (r=workerMarks R)↔i=0 by dsimp [r];omega]
  · let r:=sourceMarks R bg+i
    have bound:sourceMarks R bg≤r ∧ r<sourceMarks R bg+R.length := by dsimp [r];omega
    change (post R a bg ret).mem r=_
    simp [post,execute,measureOps,execLine,inc,Image.write,LaunchImage.markFile,bound,show r≠Reg.tmp by change r≠24;dsimp [r];omega,show r≠Reg.sweepQuota by change r≠110;dsimp [r];omega,show (r=sourceMarks R bg)↔i=0 by dsimp [r];omega]
private def seedWords {w} (a : Image w) (f m : ℕ) : List (ℕ×BitVec w) :=
  [(20,a.mem Reg.seven),(21,BitVec.ofNat w m*a.mem Reg.seven),(22,a.mem Reg.frozenLog),(23,a.mem Reg.treeScratch),
   (25,a.mem Reg.oldText),(26,a.mem Reg.nextText),(27,BitVec.ofNat w f*a.mem Reg.seven+a.mem Reg.frozenLog),
   (28,BitVec.ofNat w m-BitVec.ofNat w f),(29,a.mem 3),(30,a.mem Reg.five)]
private theorem seedCells {w} (R : Program) (a : Image w) (f s : ℕ) (bg ret : Fin 3)
    (zero : a.mem Reg.zero=0) (fr : a.mem Reg.frozenCount=BitVec.ofNat w f) :
    let rows:=seedWords a f (2^Nat.clog 2 f)
    (post R (afterSeed a f s) bg ret).cells=rows.foldl (fun c kv=>c.update (snapshotBank,kv.1) kv.2) a.cells := by
  simp [post,afterSeed,mbase,seedWords,execute,launchOps,seedOps,quotaOps,measureOps,execLine,Image.write,LaunchImage.markFile,copy,clear,inc,virtualWord,
    Reg.frozenCount,Reg.zero,Reg.oldText,Reg.nextText,Reg.frozenLog,Reg.treeScratch,Reg.baseLength,Reg.snapCursor,Reg.snapLimit,Reg.head,Reg.tail,Reg.workReady,Reg.initReady,Reg.rawLeft,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,Reg.m,Reg.tmp,Reg.ptr,Reg.seven,Reg.five] at zero fr ⊢
  simp_all
private theorem foldRows {w} (rows : List (ℕ×BitVec w)) (c : Cells w) (b i : ℕ) :
    (rows.foldl (fun c kv=>c.update (snapshotBank,kv.1) kv.2) c) (b,i)=if b=snapshotBank then ((rows.reverse.lookup i).getD (c (b,i))) else c (b,i) := by
  induction rows generalizing c with
  | nil=>simp
  | cons p rest ih=>
    cases p with | mk j x=>
      simp only [List.foldl_cons,ih,List.reverse_cons,List.lookup_append,List.lookup_cons,List.lookup_nil]
      by_cases bank:b=snapshotBank <;> by_cases key:i=j <;> simp [bank,key, Finsupp.update_apply,beq_eq_false_iff_ne.mpr]
private theorem otherCount {w} (a b : Image w) (k : ℕ) (h : ∀j,b.cells (k,j)=a.cells (k,j)) : b.bankCount k=a.bankCount k := by
  unfold Image.bankCount;congr 2;ext x;simp only [Finset.mem_filter,Finsupp.mem_support_iff]
  rcases x with ⟨i,j⟩;by_cases eq:i=k
  · subst i;rw [h]
  · simp [eq]
private theorem seedRet {w} (a : Image w) (f s : ℕ) (ret : Fin 3) (z : a.mem Reg.zero=0) (fr : a.mem Reg.frozenCount=BitVec.ofNat w f) :
    (afterSeed a f s).bankCount ret.val=a.bankCount ret.val := by
  have cells:=seedCells [] a f s 0 0 z fr
  change (afterSeed a f s).cells=_ at cells
  apply otherCount;intro j;rw [cells,foldRows,if_neg (by change ret.val≠3;omega)]
private theorem afterRead {w} (a : Image w) (f s : ℕ) (r : ℕ)
    (skip : r∉([Reg.m,Reg.ptr,Reg.tmp,Reg.logNow,Reg.logPower]:List ℕ)) : (afterSeed a f s).mem r=(execute a launchOps).mem r := by
  have f1 : ∀i∈seedOps,dest i≠some r := by
    simp [seedOps,virtualWord,dest,copy,clear,ne_comm] at *;tauto
  have st:=keepReg (mbase a f) seedOps r f1
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at skip
  obtain ⟨nm,_,_,nn,np⟩:=skip
  unfold afterSeed
  simp only [Image.write,Function.update_of_ne nn,Function.update_of_ne np];rw [st];simp [mbase,Image.write,nm]
private theorem ofSub {w} {a b : ℕ} (h : b≤a) : BitVec.ofNat w a-BitVec.ofNat w b=BitVec.ofNat w (a-b) := by
  conv_lhs => lhs;rw [show a=a-b+b by omega,←BitVec.ofNat_add_ofNat]
  simp
private theorem ofDiv {w} {m q : ℕ} (fm:m<2^w) (fq:q<2^w) : BitVec.ofNat w m/BitVec.ofNat w q=BitVec.ofNat w (m/q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fm,Nat.mod_eq_of_lt fq,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) fm)]
private theorem launchLow {w} (a : Image w) (r : ℕ) (skip : r∉([97,98,99,64,65,102,103,20,104,105,106,107,111]:List ℕ)) :
    (execute a launchOps).mem r=a.mem r := by
  apply keepReg
  simp [launchOps,dest,copy,clear,Reg.baseLength,Reg.snapCursor,Reg.snapLimit,Reg.head,Reg.tail,Reg.workReady,Reg.initReady,Reg.rawLeft,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,Reg.m,ne_comm] at *;tauto
private theorem afterConst {w} (a : Image w) (f s : ℕ) (r : ℕ) (h : constants r) : (afterSeed a f s).mem r=a.mem r := by
  simp [constants] at h;rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> rw [afterRead _ _ _ _ (by decide),launchLow _ _ (by decide)]
private theorem reads {w} (R : Program) (a : Image w) (f s n q : ℕ) (bg ret : Fin 3)
    (one : a.mem Reg.one=1) (zero : a.mem Reg.zero=0) (two : a.mem Reg.two=2) (five : a.mem Reg.five=5)
    (seven : a.mem Reg.seven=7) (work : a.mem Reg.workFactor=BitVec.ofNat w 131072) (rounds : a.mem Reg.rounds=BitVec.ofNat w q)
    (fr : a.mem Reg.frozenCount=BitVec.ofNat w f) (sz : a.mem Reg.scale=BitVec.ofNat w s) (ln : a.mem 3=BitVec.ofNat w n)
    (ns : n ≤ s) (qfit : q<2^w) (mfit : a.bankCount ret.val<2^w) :
    let b:=post R (afterSeed a f s) bg ret
    b.mem Reg.workQuota=BitVec.ofNat w (131072*(1+Nat.clog 2 s)) ∧ b.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (a.bankCount ret.val) q) ∧
    b.mem Reg.baseLength=BitVec.ofNat w n ∧ b.mem Reg.snapCursor=0 ∧ b.mem Reg.snapLimit=BitVec.ofNat w (2*s-n) ∧
    b.mem Reg.head=0 ∧ b.mem Reg.tail=0 ∧ b.mem Reg.workReady=0 ∧ b.mem Reg.initReady=0 ∧ b.mem Reg.rawLeft=0 ∧
    b.mem Reg.bgTag=a.mem Reg.k ∧ b.mem Reg.bgPos=BitVec.ofNat w s ∧ b.mem Reg.bgLetter=0 ∧ b.mem Reg.bgPending=2 := by
  intro b
  have low (r : ℕ) (lo:r<128) (ne1:r≠Reg.tmp) (ne2:r≠Reg.sweepQuota) (ne3:r≠Reg.workQuota)
      (skip : r∉([Reg.m,Reg.ptr,Reg.tmp,Reg.logNow,Reg.logPower]:List ℕ)) : b.mem r=(execute a launchOps).mem r :=
    (postLow _ _ _ _ r lo ne1 ne2 ne3).trans (afterRead _ _ _ r skip)
  have oa := afterConst a f s Reg.one (by unfold constants;decide)
  have wa := afterConst a f s Reg.workFactor (by unfold constants;decide)
  have qa := afterConst a f s Reg.rounds (by unfold constants;decide)
  have level : (afterSeed a f s).mem Reg.logNow=BitVec.ofNat w (Nat.clog 2 s) := by simp [afterSeed,Image.write]
  refine ⟨?_,?_,?_⟩
  · change (post _ _ _ _).mem _=_;rw [postWorker,oa,wa,level,one,work];rw [show 1+Nat.clog 2 s=Nat.clog 2 s+1 by omega,Nat.mul_comm,←BitVec.ofNat_mul_ofNat,←BitVec.ofNat_add_ofNat];rfl
  · change (post _ _ _ _).mem _=_;rw [postRet,qa,rounds,oa,one,seedRet _ _ _ _ zero fr,ofDiv mfit qfit];exact BitVec.ofNat_add_ofNat _ 1
  · have double : BitVec.ofNat w s+BitVec.ofNat w s=BitVec.ofNat w (2*s) := by rw [BitVec.ofNat_add_ofNat,Nat.two_mul]
    have vals := And.intro zero (And.intro two sz)
    simp [Reg.zero,Reg.two,Reg.scale] at vals;obtain ⟨z,two',sz'⟩:=vals
    repeat' apply And.intro
    all_goals rw [low _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals simp [execute,launchOps,execLine,Image.write,copy,clear,Reg.baseLength,Reg.snapCursor,Reg.snapLimit,Reg.scale,Reg.head,Reg.tail,Reg.workReady,Reg.initReady,Reg.rawLeft,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,Reg.m,Reg.zero,Reg.two,z,two',sz',ln,double,ofSub (w:=w) (a:=2*s) (b:=n) (by omega)]
private theorem highRead {w} (R : Program) (a : Image w) (f s : ℕ) (bg ret : Fin 3) (r : ℕ) (lo : 128≤r)
    (out1 : ¬(workerMarks R≤r ∧ r<workerMarks R+seededSnapshot.length)) (out2 : ¬(sourceMarks R bg≤r ∧ r<sourceMarks R bg+R.length)) :
    (post R (afterSeed a f s) bg ret).mem r=a.mem r := by
  have low : (post R (afterSeed a f s) bg ret).mem r=(afterSeed a f s).mem r := by
    simp [post,execute,quotaOps,measureOps,execLine,inc,Image.write,LaunchImage.markFile,out1,out2,show r≠Reg.tmp by change r≠24;omega,show r≠Reg.sweepQuota by change r≠110;omega,show r≠Reg.workQuota by change r≠100;omega]
  rw [low,afterRead _ _ _ _ (by simp [Reg.m,Reg.ptr,Reg.tmp,Reg.logNow,Reg.logPower];omega),launchLow _ _ (by simp;omega)]

private theorem normalizeRows {w} (a : Image w) (f n : ℕ) (five : a.mem Reg.five=5) (seven : a.mem Reg.seven=7) (ln : a.mem 3=BitVec.ofNat w n) :
    let m:=2^Nat.clog 2 f
    seedWords a f m=[(20,7),(21,BitVec.ofNat w (7*m)),(22,a.mem Reg.frozenLog),(23,a.mem Reg.treeScratch),(25,a.mem Reg.oldText),(26,a.mem Reg.nextText),
        (27,a.mem Reg.frozenLog+BitVec.ofNat w (7*f)),(28,BitVec.ofNat w (m-f)),(29,BitVec.ofNat w n),(30,5)] := by
  intro m;have mf:f ≤ m :=Nat.le_pow_clog (by decide) f
  simp only [seedWords,seven,five,ln,ofSub mf];congr 1 <;> simp [←BitVec.ofNat_mul_ofNat,Nat.mul_comm,add_comm,BitVec.mul_comm]

theorem solution (R : Program) (w : ℕ) (u : LaunchImage.Image w) (rotate : Bool) (f s n q : ℕ) (bg ret : Fin 3) :
    let a:=if rotate then LaunchImage.execute u LaunchImage.rotateOps else u
    a.mem Reg.one=1 → a.mem Reg.zero=0 → a.mem Reg.two=2 → a.mem Reg.five=5 → a.mem Reg.seven=7 →
    a.mem Reg.workFactor=BitVec.ofNat w 131072 → a.mem Reg.rounds=BitVec.ofNat w q →
    a.mem Reg.frozenCount=BitVec.ofNat w f → a.mem Reg.scale=BitVec.ofNat w s → a.mem 3=BitVec.ofNat w n →
    n ≤ s → q<2^w → a.bankCount ret.val<2^w →
    let b:=LaunchImage.result R rotate u f s bg ret;let m:=2^Nat.clog 2 f
    let rows : List (ℕ×BitVec w):=[(20,7),(21,BitVec.ofNat w (7*m)),(22,a.mem Reg.frozenLog),(23,a.mem Reg.treeScratch),
      (25,a.mem Reg.oldText),(26,a.mem Reg.nextText),(27,a.mem Reg.frozenLog+BitVec.ofNat w (7*f)),(28,BitVec.ofNat w (m-f)),(29,BitVec.ofNat w n),(30,5)]
    b.mem Reg.workQuota=BitVec.ofNat w (131072*(1+Nat.clog 2 s)) ∧ b.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (a.bankCount ret.val) q) ∧
    b.mem Reg.baseLength=BitVec.ofNat w n ∧ b.mem Reg.snapCursor=0 ∧ b.mem Reg.snapLimit=BitVec.ofNat w (2*s-n) ∧
    b.mem Reg.head=0 ∧ b.mem Reg.tail=0 ∧ b.mem Reg.workReady=0 ∧ b.mem Reg.initReady=0 ∧ b.mem Reg.rawLeft=0 ∧
    b.mem Reg.bgTag=a.mem Reg.k ∧ b.mem Reg.bgPos=BitVec.ofNat w s ∧ b.mem Reg.bgLetter=0 ∧ b.mem Reg.bgPending=2 ∧
    (∀ i<seededSnapshot.length,b.mem (workerMarks R+i)=if i=0 then 0-1 else 0) ∧
    (∀ i<R.length,b.mem (sourceMarks R bg+i)=if i=0 then 0-1 else 0) ∧
    (∀ r≥128,¬(workerMarks R≤r ∧ r<workerMarks R+seededSnapshot.length) → ¬(sourceMarks R bg≤r ∧ r<sourceMarks R bg+R.length) → b.mem r=a.mem r) ∧
    ∀ j v,b.cells (j,v)=if j=snapshotBank then (rows.reverse.lookup v).getD (a.cells (j,v)) else a.cells (j,v) := by
  intro a one zero two five seven work rounds fr sz ln ns qfit mfit b m rows
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩:=reads R a f s n q bg ret one zero two five seven work rounds fr sz ln ns qfit mfit
  obtain ⟨hw,hs⟩:=postMarks R (afterSeed a f s) bg ret
  refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,hw,hs,highRead R a f s bg ret,?_⟩
  intro j v
  have cr:=seedCells R a f s bg ret zero fr
  have eq:seedWords a f m=rows := normalizeRows a f n five seven ln
  change (post R (afterSeed a f s) bg ret).cells (j,v)=_;rw [cr,foldRows,eq]
