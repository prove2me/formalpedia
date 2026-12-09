-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_quantitative_boot
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:54:28.374617+00:00
-- url     : https://prove2.me/submissions/4bf8ab96-6997-4603-9e42-08e4c1678505

import Theorems.hex_a8.hex_e0.Thm_DynApproxIdx_Main_native_fifo_phase_launch
import Theorems.hex_5c.hex_6c.Thm_DynApproxIdx_Main_native_fifo_phase_launch_values
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Theorems.hex_08.hex_5f.Thm_DynApproxIdx_Main_native_fifo_bootstrap
import Theorems.hex_ec.hex_f6.Thm_DynApproxIdx_Main_native_fifo_source_job_progress
import Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def put {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i v with pc:=loc}}

private def go {w : ℕ} (c : BankConfig w) (loc : ℕ) : BankConfig w :=
  {c with cpu:={c.cpu with pc:=loc}}

@[simp] private theorem readPut {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]

@[simp] private theorem readGo {w : ℕ} (c : BankConfig w) (loc a : ℕ) :
    (go c loc).cpu.mem a = c.cpu.mem a := rfl

private theorem next {w t : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c x y : BankConfig w}
    (h : bankRun L ω c t=x) (g : bankStep L ω x=y) : bankRun L ω c (t+1)=y := by
  change (bankStep L ω)^[t+1] c=_
  rw [Function.iterate_succ_apply']
  change bankStep L ω (bankRun L ω c t)=y
  rw [h]; exact g

private theorem addAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.add i j k))) (v : BitVec w) (hv : c.cpu.mem j+c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem subAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.sub i j k))) (v : BitVec w) (hv : c.cpu.mem j-c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]


private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a<b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim

private theorem selectLive {w : ℕ} (L : BankProgram) (loc : Label→ℕ) (b : Fin 3)
    (linked : ∀ i<5,L[loc .runLive+i]?=(choose Reg.live loc Label.liveImage)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (pc:c.cpu.pc=loc .runLive) (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val)
    (one:c.cpu.mem Reg.one=1) (wide:6<2^(w-1)) :
    ∃ t,2 ≤ t ∧ t ≤ 5 ∧ let d:=bankRun L ω c t;d.cpu.pc=loc (.liveImage b) ∧ d.cpu.input=c.cpu.input ∧
      d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧
      ∀ i,i≠Reg.tmp → d.cpu.mem i=c.cpu.mem i := by
  have p0:L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)):=linked 0 (by decide)
  have p1:L[loc .runLive+1]?=some (.core (.bltz Reg.tmp (loc (.liveImage 0)))):=linked 1 (by decide)
  have p2:L[loc .runLive+2]?=some (.core (.sub Reg.tmp Reg.tmp Reg.one)):=linked 2 (by decide)
  have p3:L[loc .runLive+3]?=some (.core (.bltz Reg.tmp (loc (.liveImage 1)))):=linked 3 (by decide)
  have p4:L[loc .runLive+4]?=some (.core (.jmp (loc (.liveImage 2)))):=linked 4 (by decide)
  have sign0:((0:BitVec w)-1).msb=true:=by change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) (by omega)];decide
  have sign1:((1:BitVec w)-1).msb=false:=by simp
  have sign2:((BitVec.ofNat w 2)-1).msb=false:=by change (BitVec.ofNat w 2-BitVec.ofNat w 1).msb=false;rw [smallDiff _ _ (by omega) (by omega)];decide
  have minus2:BitVec.ofNat w 2-1=1:=by change BitVec.ofNat w (1+1)-1=1;rw [BitVec.ofNat_add];simp
  fin_cases b
  · change c.cpu.mem Reg.live=BitVec.ofNat w 0 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 0-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 0-1:=rfl
    let x2:=go x1 (loc (.liveImage 0))
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 true (by rw [w1];exact sign0))
    refine ⟨2,by decide,by decide,?_⟩
    dsimp only;rw [h2];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 1 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 1-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 1-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign1))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((0:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(0:BitVec w)-1:=by change (BitVec.ofNat w 1-1)-c.cpu.mem Reg.one=_;rw [one];simp
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(0:BitVec w)-1:=rfl
    let x4:=go x3 (loc (.liveImage 1))
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 true (by rw [w3];exact sign0))
    refine ⟨4,by decide,by decide,?_⟩
    dsimp only;rw [h4];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x4,x3,x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 2 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 2-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 2-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign2))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((1:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(1:BitVec w)-1:=by change (BitVec.ofNat w 2-1)-c.cpu.mem Reg.one=_;rw [one];rw [minus2]
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(1:BitVec w)-1:=rfl
    let x4:=go x3 (loc .runLive+4)
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 false (by rw [w3];exact sign1))
    let x5:=go x4 (loc (.liveImage 2))
    have h5:bankRun L ω c 5=x5:=next h4 (jumpAt (ep:=loc .runLive+4) rfl p4)
    refine ⟨5,by decide,by decide,?_⟩
    dsimp only;rw [h5];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x5,x4,x3,x2,x1,hi]
private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]

private theorem imageOpen (R : Program) (cap slice : ℕ) (b : Fin 3) (loc : Label→ℕ) (L : BankProgram)
    (linked:∀ i,i<(block R cap slice loc (.liveImage b)).length → L[loc (.liveImage b)+i]?=(block R cap slice loc (.liveImage b))[i]?) :
    ∀ j,L[loc (.liveImage b)]?≠some (.core (.read j)) := by
  let θ:=sourceLayout R b (loc (.liveImage b)) (loc (.liveImage b)) (loc .liveDone) (loc .trap) true
  have head:(θ.code R)[0]?=some (.core (.sub 19 21 4)):=rfl
  have p:=linked 0 (List.getElem?_eq_some_iff.mp head).choose
  change L[loc (.liveImage b)+0]?=(θ.code R)[0]? at p;rw [Nat.add_zero,head] at p
  intro j bad;rw [p] at bad;cases bad
private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)


private def bootEdit (s j : ℕ) : Op := if j<s then .ins j 0 else .del 0
private def controlFile (r : ℕ) : Prop := r ∉ ({16,17,18,20,21,24,81,82}:Finset ℕ)
private theorem bootControl (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (link : ∀ l i,i < (block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    {w : ℕ} (ω : ℕ→BitVec w) (c : BankConfig w) (s j : ℕ) (limit:j ≤ 2*s) (wide:2*s+8<2^(w-1))
    (pc:c.cpu.pc=loc .liveDone) (empty:c.cpu.input=[]) (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0)
    (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) (three:c.cpu.mem Reg.three=BitVec.ofNat w 3)
    (boot:c.cpu.mem Reg.booting=1) (cursor:c.cpu.mem Reg.bootCursor=BitVec.ofNat w j) (scale:c.cpu.mem Reg.minimum=BitVec.ofNat w s) :
    ∃ t,t≤16 ∧ let d:=bankRun L ω c t;d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧
      (∀ r,controlFile r → d.cpu.mem r=c.cpu.mem r) ∧ (∀ a≤t,¬BankCompleted L (bankRun L ω c a)) ∧
      (if j<2*s then d.cpu.pc=loc .runLive ∧ d.cpu.mem Reg.booting=1 ∧ d.cpu.mem Reg.bootCursor=BitVec.ofNat w (j+1) ∧
        ∀ x : Config w,JobInput d (feed x (bootEdit s j).words) (bootEdit s j).words
      else d.cpu.pc=loc .launch ∧ d.cpu.mem Reg.booting=0) :=by
  have atRun:L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)):=link .runLive 0 (by change 0<5;decide)
  have atLaunch:L[loc .launch]?=some (copy Reg.baseLength 3):=link .launch 0 (by change 0<15;decide)
  have op0:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=link .liveDone 0 (by change 0<3;decide)
  have op1:L[loc .liveDone+1]?=some (.core (.bltz Reg.tmp (loc .round))):=link .liveDone 1 (by change 1<3;decide)
  have op2:L[loc .liveDone+2]?=some (.core (.jmp (loc .bootNext))):=link .liveDone 2 (by change 2<3;decide)
  let x:=put c (loc .liveDone+1) Reg.tmp 0
  let y:=go x (loc .liveDone+2)
  let u:=go y (loc .bootNext)
  have first:bankRun L ω c 1=x:=next (show bankRun L ω c 0=c from rfl) (subAt pc op0 _ (by rw [boot,one];simp))
  have second:bankRun L ω c 2=y:=next first (branchAt (ep:=loc .liveDone+1) rfl op1 false (by simp [x]))
  have third:bankRun L ω c 3=u:=next second (jumpAt (ep:=loc .liveDone+2) rfl op2)
  have p0:L[loc .bootNext]?=some (.core (.sub Reg.tmp Reg.bootCursor Reg.minimum)):=link .bootNext 0 (by change 0<5;decide)
  have p1:L[loc .bootNext+1]?=some (.core (.bltz Reg.tmp (loc .bootIns))):=link .bootNext 1 (by change 1<5;decide)
  have p2:L[loc .bootNext+2]?=some (.core (.sub Reg.tmp Reg.tmp Reg.minimum)):=link .bootNext 2 (by change 2<5;decide)
  have p3:L[loc .bootNext+3]?=some (.core (.bltz Reg.tmp (loc .bootDel))):=link .bootNext 3 (by change 3<5;decide)
  have p4:L[loc .bootNext+4]?=some (.core (.jmp (loc .bootFinished))):=link .bootNext 4 (by change 4<5;decide)
  let a:=put u (loc .bootNext+1) Reg.tmp (BitVec.ofNat w j-BitVec.ofNat w s)
  have four:bankRun L ω c 4=a:=next third (subAt (ep:=loc .bootNext) rfl p0 _ (by simp [u,y,x,cursor,scale]))
  have bit: (a.cpu.mem Reg.tmp).msb=decide (j<s):=smallDiff j s (by omega) (by omega)
  by_cases firstHalf:j<s
  · have more:j<2*s:=by omega
    let h:=go a (loc .bootIns)
    have hr:bankRun L ω c 5=h:=next four (branchAt (ep:=loc .bootNext+1) rfl p1 true (by rw [bit];simp [firstHalf]))
    have ci0:L[loc .bootIns]?=some (.core (.add 16 5 5)):=link .bootIns 0 (by change 0<7;decide)
    let s0:=put h (loc .bootIns+1) 16 (0)
    have run0:bankRun L ω c 6=s0:=next hr (addAt (ep:=loc .bootIns) rfl ci0 _ (by simp [h,a,u,y,x,cursor,scale,two,three,one,zero]))
    have ci1:L[loc .bootIns+1]?=some (.core (.add 17 82 5)):=link .bootIns 1 (by change 1<7;decide)
    let s1:=put s0 (loc .bootIns+2) 17 (BitVec.ofNat w j)
    have run1:bankRun L ω c 7=s1:=next run0 (addAt (ep:=loc .bootIns+1) rfl ci1 _ (by simp [s0,h,a,u,y,x,cursor,scale,two,three,one,zero]))
    have ci2:L[loc .bootIns+2]?=some (.core (.add 18 5 5)):=link .bootIns 2 (by change 2<7;decide)
    let s2:=put s1 (loc .bootIns+3) 18 (0)
    have run2:bankRun L ω c 8=s2:=next run1 (addAt (ep:=loc .bootIns+2) rfl ci2 _ (by simp [s1,s0,h,a,u,y,x,cursor,scale,two,three,one,zero]))
    have ci3:L[loc .bootIns+3]?=some (.core (.add 21 85 5)):=link .bootIns 3 (by change 3<7;decide)
    let s3:=put s2 (loc .bootIns+4) 21 (BitVec.ofNat w 3)
    have run3:bankRun L ω c 9=s3:=next run2 (addAt (ep:=loc .bootIns+3) rfl ci3 _ (by simp [s2,s1,s0,h,a,u,y,x,cursor,scale,two,three,one,zero]))
    have ci4:L[loc .bootIns+4]?=some (.core (.add 20 5 5)):=link .bootIns 4 (by change 4<7;decide)
    let s4:=put s3 (loc .bootIns+5) 20 (0)
    have run4:bankRun L ω c 10=s4:=next run3 (addAt (ep:=loc .bootIns+4) rfl ci4 _ (by simp [s3,s2,s1,s0,h,a,u,y,x,cursor,scale,two,three,one,zero]))
    have ci5:L[loc .bootIns+5]?=some (.core (.add 82 82 4)):=link .bootIns 5 (by change 5<7;decide)
    let s5:=put s4 (loc .bootIns+6) 82 (BitVec.ofNat w (j+1))
    have run5:bankRun L ω c 11=s5:=next run4 (addAt (ep:=loc .bootIns+5) rfl ci5 _ (by simp [s4,s3,s2,s1,s0,h,a,u,y,x,cursor,scale,two,three,one,zero,BitVec.ofNat_add]))
    have last:L[loc .bootIns+6]?=some (.core (.jmp (loc .runLive))):=link .bootIns 6 (by change 6<7;decide)
    let d:=go s5 (loc .runLive)
    have dest:bankRun L ω c 12=d:=next run5 (jumpAt (ep:=loc .bootIns+6) rfl last)
    have nb:¬BankCompleted L d:=by rintro ⟨⟨r,h⟩,_⟩;change L[loc .runLive]?=_ at h;rw [atRun] at h;cases h
    refine ⟨12,by decide,?_⟩;dsimp only;rw [dest]
    refine ⟨empty,rfl,rfl,rfl,?_,noEarly L ω c _ (dest▸nb),?_⟩
    · intro r hr
      have n16:r≠16:=fun eq=>hr (by rw [eq];decide)
      have n17:r≠17:=fun eq=>hr (by rw [eq];decide)
      have n18:r≠18:=fun eq=>hr (by rw [eq];decide)
      have n20:r≠20:=fun eq=>hr (by rw [eq];decide)
      have n21:r≠21:=fun eq=>hr (by rw [eq];decide)
      have n24:r≠24:=fun eq=>hr (by rw [eq];decide)
      have n81:r≠81:=fun eq=>hr (by rw [eq];decide)
      have n82:r≠82:=fun eq=>hr (by rw [eq];decide)
      simp [d,s5,s4,s3,s2,s1,s0,h,a,u,y,x,Reg.tmp,n16,n17,n18,n20,n21,n24,n81,n82]
    · rw [if_pos more]
      refine ⟨rfl,?_,rfl,?_⟩
      · simpa [d,s5,s4,s3,s2,s1,s0,h,a,u,y,x] using boot
      · intro cfg;unfold bootEdit;rw [if_pos firstHalf]
        refine ⟨by simp [Op.words],rfl,?_,?_,?_⟩
        · change (0:BitVec w)=BitVec.ofNat w d.cpu.input.length;change (0:BitVec w)=BitVec.ofNat w c.cpu.input.length;simp [empty]
        · intro r hr;change r<3 at hr;interval_cases r <;>rfl
        · change [0,j,0]=[0,j,0]++c.cpu.input;rw [empty,List.append_nil]
  · let h:=go a (loc .bootNext+2)
    have hr:bankRun L ω c 5=h:=next four (branchAt (ep:=loc .bootNext+1) rfl p1 false (by rw [bit];simp [firstHalf]))
    have diff:BitVec.ofNat w j-BitVec.ofNat w s=BitVec.ofNat w (j-s):=by
      have je:j=(j-s)+s:=by omega
      conv => lhs;rw [je,BitVec.ofNat_add]
      simp
    let p:=put h (loc .bootNext+3) Reg.tmp (BitVec.ofNat w (j-s)-BitVec.ofNat w s)
    have pr:bankRun L ω c 6=p:=next hr (subAt (ep:=loc .bootNext+2) rfl p2 _ (by simp [h,a,u,y,x,scale,diff]))
    have mid:(p.cpu.mem Reg.tmp).msb=decide (j-s<s):=smallDiff (j-s) s (by omega) (by omega)
    by_cases more:j<2*s
    · let b:=go p (loc .bootDel)
      have br:bankRun L ω c 7=b:=next pr (branchAt (ep:=loc .bootNext+3) rfl p3 true (by rw [mid];exact decide_eq_true (by omega)))
      have ci0:L[loc .bootDel]?=some (.core (.add 16 4 5)):=link .bootDel 0 (by change 0<6;decide)
      let s0:=put b (loc .bootDel+1) 16 (1)
      have run0:bankRun L ω c 8=s0:=next br (addAt (ep:=loc .bootDel) rfl ci0 _ (by simp [b,p,h,a,u,y,x,cursor,scale,two,three,one,zero]))
      have ci1:L[loc .bootDel+1]?=some (.core (.add 17 5 5)):=link .bootDel 1 (by change 1<6;decide)
      let s1:=put s0 (loc .bootDel+2) 17 (0)
      have run1:bankRun L ω c 9=s1:=next run0 (addAt (ep:=loc .bootDel+1) rfl ci1 _ (by simp [s0,b,p,h,a,u,y,x,cursor,scale,two,three,one,zero]))
      have ci2:L[loc .bootDel+2]?=some (.core (.add 21 84 5)):=link .bootDel 2 (by change 2<6;decide)
      let s2:=put s1 (loc .bootDel+3) 21 (BitVec.ofNat w 2)
      have run2:bankRun L ω c 10=s2:=next run1 (addAt (ep:=loc .bootDel+2) rfl ci2 _ (by simp [s1,s0,b,p,h,a,u,y,x,cursor,scale,two,three,one,zero]))
      have ci3:L[loc .bootDel+3]?=some (.core (.add 20 5 5)):=link .bootDel 3 (by change 3<6;decide)
      let s3:=put s2 (loc .bootDel+4) 20 (0)
      have run3:bankRun L ω c 11=s3:=next run2 (addAt (ep:=loc .bootDel+3) rfl ci3 _ (by simp [s2,s1,s0,b,p,h,a,u,y,x,cursor,scale,two,three,one,zero]))
      have ci4:L[loc .bootDel+4]?=some (.core (.add 82 82 4)):=link .bootDel 4 (by change 4<6;decide)
      let s4:=put s3 (loc .bootDel+5) 82 (BitVec.ofNat w (j+1))
      have run4:bankRun L ω c 12=s4:=next run3 (addAt (ep:=loc .bootDel+4) rfl ci4 _ (by simp [s3,s2,s1,s0,b,p,h,a,u,y,x,cursor,scale,two,three,one,zero,BitVec.ofNat_add]))
      have last:L[loc .bootDel+5]?=some (.core (.jmp (loc .runLive))):=link .bootDel 5 (by change 5<6;decide)
      let d:=go s4 (loc .runLive)
      have dest:bankRun L ω c 13=d:=next run4 (jumpAt (ep:=loc .bootDel+5) rfl last)
      have nb:¬BankCompleted L d:=by rintro ⟨⟨r,h⟩,_⟩;change L[loc .runLive]?=_ at h;rw [atRun] at h;cases h
      refine ⟨13,by decide,?_⟩;dsimp only;rw [dest]
      refine ⟨empty,rfl,rfl,rfl,?_,noEarly L ω c _ (dest▸nb),?_⟩
      · intro r hr
        have n16:r≠16:=fun eq=>hr (by rw [eq];decide)
        have n17:r≠17:=fun eq=>hr (by rw [eq];decide)
        have n18:r≠18:=fun eq=>hr (by rw [eq];decide)
        have n20:r≠20:=fun eq=>hr (by rw [eq];decide)
        have n21:r≠21:=fun eq=>hr (by rw [eq];decide)
        have n24:r≠24:=fun eq=>hr (by rw [eq];decide)
        have n81:r≠81:=fun eq=>hr (by rw [eq];decide)
        have n82:r≠82:=fun eq=>hr (by rw [eq];decide)
        simp [d,s4,s3,s2,s1,s0,b,p,h,a,u,y,x,Reg.tmp,n16,n17,n18,n20,n21,n24,n81,n82]
      · rw [if_pos more]
        refine ⟨rfl,?_,rfl,?_⟩
        · simpa [d,s4,s3,s2,s1,s0,b,p,h,a,u,y,x] using boot
        · intro cfg;unfold bootEdit;rw [if_neg firstHalf]
          refine ⟨by simp [Op.words],rfl,?_,?_,?_⟩
          · change (0:BitVec w)=BitVec.ofNat w c.cpu.input.length;simp [empty]
          · intro r hr;change r<2 at hr;interval_cases r <;>rfl
          · change [1,0]=[1,0]++c.cpu.input;rw [empty,List.append_nil]
    · have lastRound:¬ j<2*s:=more
      let b:=go p (loc .bootNext+4)
      have br:bankRun L ω c 7=b:=next pr (branchAt (ep:=loc .bootNext+3) rfl p3 false (by rw [mid];exact decide_eq_false (by omega)))
      let g:=go b (loc .bootFinished)
      have gr:bankRun L ω c 8=g:=next br (jumpAt (ep:=loc .bootNext+4) rfl p4)
      have ci0:L[loc .bootFinished]?=some (.core (.add 81 5 5)):=link .bootFinished 0 (by change 0<2;decide)
      let s0:=put g (loc .bootFinished+1) 81 (0)
      have run0:bankRun L ω c 9=s0:=next gr (addAt (ep:=loc .bootFinished) rfl ci0 _ (by simp [g,b,p,h,a,u,y,x,cursor,scale,two,three,one,zero]))
      have last:L[loc .bootFinished+1]?=some (.core (.jmp (loc .launch))):=link .bootFinished 1 (by change 1<2;decide)
      let d:=go s0 (loc .launch)
      have dest:bankRun L ω c 10=d:=next run0 (jumpAt (ep:=loc .bootFinished+1) rfl last)
      have nb:¬BankCompleted L d:=by rintro ⟨⟨r,h⟩,_⟩;change L[loc .launch]?=_ at h;rw [atLaunch] at h;cases h
      refine ⟨10,by decide,?_⟩;dsimp only;rw [dest]
      refine ⟨empty,rfl,rfl,rfl,?_,noEarly L ω c _ (dest▸nb),?_⟩
      · intro r hr
        have n16:r≠16:=fun eq=>hr (by rw [eq];decide)
        have n17:r≠17:=fun eq=>hr (by rw [eq];decide)
        have n18:r≠18:=fun eq=>hr (by rw [eq];decide)
        have n20:r≠20:=fun eq=>hr (by rw [eq];decide)
        have n21:r≠21:=fun eq=>hr (by rw [eq];decide)
        have n24:r≠24:=fun eq=>hr (by rw [eq];decide)
        have n81:r≠81:=fun eq=>hr (by rw [eq];decide)
        have n82:r≠82:=fun eq=>hr (by rw [eq];decide)
        simp [d,s0,g,b,p,h,a,u,y,x,Reg.tmp,n16,n17,n18,n20,n21,n24,n81,n82]
      · rw [if_neg lastRound];exact ⟨rfl,rfl⟩

private def forwardRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) : Prop:=∃ t,BankCompleted L (bankRun L ω c t)
private theorem inheritRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (t : ℕ)
    (ok:¬BankCompleted L (bankRun L ω c t)) (later:forwardRead L ω c) :forwardRead L ω (bankRun L ω c t):=by
  obtain ⟨n,h⟩:=later
  have hn:¬n ≤ t:=fun he=>noEarly L ω c t ok n he h
  obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ n)
  exact ⟨a,by rwa [ha,runAdd] at h⟩

private def bootFile (R : Program) (i : ℕ) : Prop := 2 ≤ i ∧ (i < 16 ∨ 22 ≤ i) ∧ i≠24 ∧ (i < 128 ∨ 128+R.length ≤ i)

private theorem forced {w : ℕ} (L : BankProgram) (R : Program) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w)
    (bounds:(∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t))
    (fin:(∃ y,complete R η s=some y) ∨ forwardRead L ω c) : ∃ n,IsCompleted R (run R η s n) :=by
  classical
  by_contra nf
  rcases fin with ⟨y,h⟩|⟨t,read⟩
  · have impossible:complete R η s=none:=dif_neg nf;rw [impossible] at h;cases h
  · exact bounds (fun n h=>nf ⟨n,h⟩) t read
private theorem returnOpen {w : ℕ} (L : BankProgram) (d : BankConfig w) (pc : ℕ) (loc:d.cpu.pc=pc) (op : L[pc]?=some (.core (.sub Reg.tmp Reg.booting Reg.one))) : ¬BankCompleted L d:=by
  rintro ⟨⟨j,h⟩,_⟩;rw [loc,op] at h;cases h
private theorem doneRead {w : ℕ} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i < (block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    (d : BankConfig w) (pc:d.cpu.pc=loc .liveDone) : ¬BankCompleted L d:=by
  have sub:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=linked .liveDone 0 (by change 0<3;decide)
  exact returnOpen L d _ pc sub
private theorem selectMem {w : ℕ} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb
    change a=i at hkey
    subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm
    exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩

private theorem currentSpace {w : ℕ} (b : ℕ) (c d : BankConfig w) (s : Config w)
    (hc : ∀ i,d.cells (b,i)=s.mem i) (other : ∀ k ≠ b, ∀ i,d.cells (k,i)=c.cells (k,i)) :
    (d.cells.support.card : ℕ∞) = (otherBankCells c b : ℕ∞)+usedCells s := by
  have aux : ∀ (k : ℕ×ℕ), k.1 ≠ b → d.cells k=c.cells k := fun k h => other k.1 h k.2
  have same : d.cells.support.filter (fun k => k.1 ≠ b)=c.cells.support.filter (fun k => k.1 ≠ b) := by
    ext k
    by_cases h : k.1=b
    · simp [h]
    · simp [h,Finsupp.mem_support_iff,aux k h]
  have inj : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) (↑(d.cells.support.filter (fun k => k.1=b)) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    apply Prod.ext _ he
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have setEq : {i : ℕ | s.mem i ≠ 0}=(bankKeys d b : Set ℕ) := by
    ext i; simp only [Set.mem_ofPred_eq,Finset.mem_coe,selectMem,hc]
  have total:=Finset.card_filter_add_card_filter_not (s:=d.cells.support) (fun k => k.1=b)
  unfold otherBankCells usedCells
  rw [setEq,Set.encard_coe_eq_coe_finsetCard,bankKeys,Finset.card_image_of_injOn inj,←Nat.cast_add,←same]
  exact congrArg (fun z : ℕ => (z:ℕ∞)) (total.symm.trans (Nat.add_comm _ _))


private theorem growStep {w} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) :
    (bankStep L ω c).cells.support.card≤c.cells.support.card+1 := by
  unfold bankStep;cases inst:L[c.cpu.pc]? with
  | none=>simp
  | some i=>cases i with
    | core | fetch | count=>simp
    | put b key x=>exact (Finset.card_le_card (Finsupp.support_update_subset c.cells _)).trans (Finset.card_insert_le _ _)
    | pop b=>dsimp only;split
             · simp only [Finsupp.support_erase];exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (Nat.le_succ _)
             · simp
private theorem growRun {w} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n) :
    (bankRun L ω c n).cells.support.card≤c.cells.support.card+n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [bankRun,Function.iterate_succ_apply'];exact (growStep _ _ _).trans (by change (bankRun L ω c n).cells.support.card+1≤c.cells.support.card+(n+1);omega)
private theorem firstTicks {w} (R : Program) (η : ℕ→BitVec w) (st : Config w) (N : ℕ)
    (closed:IsCompleted R (run R η st N)) (early:∀j<N,¬IsCompleted R (run R η st j)) : (N:ℕ∞)=time R η st := by
  apply le_antisymm
  · unfold time;refine le_iInf fun j=>le_iInf fun hj=>?_ 
    exact_mod_cast (show N≤j by by_contra! h; exact early j h hj)
  · exact iInf_le_of_le N (iInf_le _ closed)
private theorem noOthers {w} (c : BankConfig w) (h:∀ b≠0,∀a,c.cells (b,a)=0) : otherBankCells c 0=0 := by
  unfold otherBankCells;rw [Finset.card_eq_zero];apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk;obtain ⟨hs,hb⟩:=Finset.mem_filter.mp hk
  exact Finsupp.mem_support_iff.mp hs (h k.1 hb k.2)
private theorem bootJob (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (c : BankConfig w) (s : Config w) (header : List ℕ)
    (reached:∃ r,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨0,c⟩)
    (wide:6 < 2^(w-1)) (pc:c.cpu.pc=address R cap slice .runLive) (empty:c.cpu.input=[]) (role:c.cpu.mem Reg.live=0)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c (sourceMarks R 0) R.length s.pc)
    (word:JobInput c s header) (bank:∀ a,c.cells (0,a)=s.mem a)
    (count:(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v c.cpu.coinPos).seen 0=s.coinPos)
    (fin:(∃ y,complete R (laneWords 0 v) s=some y) ∨ forwardRead (program R cap slice) ω c) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
    ∃ t y,let d:=bankRun L ω c t;d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ complete R (laneWords 0 v) s=some y ∧ IsCompleted R y ∧
      d.cpu.output=c.cpu.output++y.output.drop s.output.length ∧ SourcePCMarks d (sourceMarks R 0) R.length y.pc ∧
      (∀ a,d.cells (0,a)=y.mem a) ∧ (∀ b≠0,∀ a,d.cells (b,a)=c.cells (b,a)) ∧ (∀ i,bootFile R i → d.cpu.mem i=c.cpu.mem i) ∧
      seen d.cpu.coinPos 0=y.coinPos ∧ (∀ b≠0,seen d.cpu.coinPos b=seen c.cpu.coinPos b) ∧ (∀ u ≤ t,¬BankCompleted L (bankRun L ω c u)) ∧ ∃ n : ℕ,(n:ℕ∞)=time R (laneWords 0 v) s ∧
        t≤5+(n+1)*(R.length+25) ∧ ∀j≤t,∃ i≤n,((bankRun L ω c j).cells.support.card:ℕ∞)≤
          (otherBankCells c 0:ℕ∞)+usedCells (run R (laneWords 0 v) s i)+5 :=by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let η:=laneWords 0 v
  let tick:=hostTick L (σ.map Op.words) last ω;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
  have labels:∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?:=(linked R cap slice).2
  obtain ⟨a,_,atime,hp,input,out,pos,cells,regs⟩:=selectLive L loc 0 (labels .runLive) ω c pc role one wide
  let x:=bankRun L ω c a
  have xpc:x.cpu.pc=loc (.liveImage 0):=hp
  have nblock:¬BankCompleted L x:=by rintro ⟨⟨j,h⟩,_⟩;rw [xpc] at h;exact imageOpen R cap slice 0 loc L (labels (.liveImage 0)) j h
  have here:∃ t,tick^[t] init=⟨0,x⟩:=by obtain ⟨r,h⟩:=reached;refine ⟨a+r,?_⟩;rw [Function.iterate_add_apply,h];exact hostUntil L ω _ last 0 c a (fun j hj=>noEarly L ω c a nblock j hj.le)
  have high:sourceMarks R 0=128:=by simp [sourceMarks]
  have mx:SourcePCMarks x (sourceMarks R 0) R.length s.pc:=fun i hi=>(regs _ (by have := high;change sourceMarks R 0+i≠24;omega)).trans (marks i hi)
  have cx:∀ i,x.cells (0,i)=s.mem i:=by intro i;change (bankRun L ω c a).cells (0,i)=_;rw [cells];exact bank i
  have oneX:x.cpu.mem 4=1:=(regs _ (by decide)).trans one;have zeroX:x.cpu.mem 5=0:=(regs _ (by decide)).trans zero
  have raw:x.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c a).cpu.input.length + 1 < _;rw [input,empty];change 1<2^(w-1);omega
  have stage:JobInput x s header:=by
    obtain ⟨len,head,tail,fields,meaning⟩:=word
    refine ⟨len,(regs _ (by decide)).trans head,?_,fun i hi=>(regs _ (by change 16+i≠24;omega)).trans (fields i hi),?_⟩
    · change (bankRun L ω c a).cpu.mem 20=_;rw [regs 20 (by decide),tail];change BitVec.ofNat w c.cpu.input.length=BitVec.ofNat w (bankRun L ω c a).cpu.input.length;rw [input]
    · rw [meaning];change header++c.cpu.input=header++(bankRun L ω c a).cpu.input;rw [input]
  have cnt:seen x.cpu.coinPos 0=s.coinPos:=by change seen (bankRun L ω c a).cpu.coinPos 0=_;rw [pos];exact count
  have tracked:=((native_fifo_matched_job_coins linked scan oneStep R cap slice k σ last 0 0 0 w ω v paired x s header here (by omega) raw xpc oneX zeroX mx stage cx cnt).2 (by decide))
  have draws (i j : ℕ) (hc:R[(run R η s i).pc]?=some (.coin j)) :ω (x.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos:=tracked.1 i j hc
  have behavior:=native_fifo_source_job_progress linked oneStep jobs R cap slice 0 true w ω η x s header (by omega) raw xpc oneX zeroX mx stage cx draws
  have localFin:(∃ y,complete R η s=some y) ∨ forwardRead L ω x:=fin.imp id (inheritRead L ω c a nblock)
  have finite:=forced L R ω η x s behavior.2 localFin
  let n:=Nat.find finite;let y:=run R η s n
  have completeY:IsCompleted R y:=Nat.find_spec finite
  have early:∀ i < n,¬IsCompleted R (run R η s i):=fun _ h=>Nat.find_min finite h
  obtain ⟨u,_,utime,ep,inp,wrote,cpos,markY,bankY,fr,fregs,peak⟩:=behavior.1 n completeY early
  let d:=bankRun L ω x u
  have atD:d.cpu.pc=loc .liveDone:=ep
  have dopen:¬BankCompleted L d:=doneRead R cap slice loc L labels d atD
  obtain ⟨r,_,_,_,_,_,_,_,trackedPos,trackedCount,others⟩:=tracked.2 n (sourceBefore R η s n completeY early)
  let e:=bankRun L ω x r
  have same:e.cpu.coinPos=d.cpu.coinPos:=trackedPos.trans cpos.symm
  have both:bankRun L ω c (a+u)=d:=runAdd L ω c a u
  refine ⟨a+u,y,?_⟩;dsimp only;rw [both]
  refine ⟨atD,inp,dif_pos finite,completeY,?_,markY,bankY,?_,?_,?_,?_,?_⟩
  · change d.cpu.output=x.cpu.output++y.output.drop s.output.length at wrote;rw [wrote];change (bankRun L ω c a).cpu.output++_= _;rw [out]
  · intro b hb j;have f:=fr b hb j;change d.cells (b,j)=(bankRun L ω c a).cells (b,j) at f;rw [cells] at f;exact f
  · intro j h;obtain ⟨lo,normal,scratch,outside⟩:=h;exact (fregs j lo normal (by rwa [high])).trans (regs j scratch)
  · change seen d.cpu.coinPos 0=y.coinPos;rw [←same];exact trackedCount
  · intro b hb;change seen d.cpu.coinPos b=seen c.cpu.coinPos b;rw [←same];have f:=others b hb;change seen e.cpu.coinPos b=seen (bankRun L ω c a).cpu.coinPos b at f;rw [pos] at f;exact f
  · refine ⟨noEarly L ω c (a+u) (both▸dopen),n,firstTicks R η s n completeY early,by omega,?_⟩
    intro j hj
    by_cases inSel:j≤a
    · refine ⟨0,Nat.zero_le _,?_⟩
      have g:=growRun L ω c j
      have gz : ((bankRun L ω c j).cells.support.card:ℕ∞)≤(c.cells.support.card:ℕ∞)+5 := by exact_mod_cast (show (bankRun L ω c j).cells.support.card≤c.cells.support.card+5 by omega)
      rw [currentSpace 0 c c s bank (fun _ _ _=>rfl)] at gz;exact gz
    · have shift:j=a+(j-a):=by omega
      obtain ⟨i,hi,hs⟩:=(peak (j-a) (by omega)).2
      have oth:otherBankCells x 0=otherBankCells c 0:=by unfold otherBankCells;change x.cells=c.cells at cells;rw [cells]
      change ((bankRun L ω x (j-a)).cells.support.card:ℕ∞)≤(otherBankCells x 0:ℕ∞)+usedCells (run R η s i)+1 at hs
      rw [oth] at hs
      refine ⟨i,hi,?_⟩;rw [shift,runAdd];exact hs.trans (add_le_add (le_refl _) (by decide : (1:ℕ∞)≤5))

private theorem floorCells {u : ℕ∞} {T : ℝ} (h : LeReal u T) : u≤(⌊T⌋₊:ℕ) := by
  obtain ⟨m,rfl,hm⟩:=h
  exact_mod_cast Nat.le_floor hm


private theorem charge {w} (L : BankProgram) (R : Program) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w)
    (n t I Z : ℕ) (exactTime:(n:ℕ∞)=time R η s) (timed : LeReal (time R η s) I)
    (resident : ∀j≤n,usedCells (run R η s j)≤(Z:ℕ∞)) (clear:otherBankCells c 0=0)
    (ticks:t≤5+(n+1)*(R.length+25))
    (trace:∀j≤t,∃i≤n,((bankRun L ω c j).cells.support.card:ℕ∞)≤(otherBankCells c 0:ℕ∞)+usedCells (run R η s i)+5) :
    t+16≤(R.length+50)*(I+1) ∧ ∀j≤t,(bankRun L ω c j).cells.support.card≤Z+5 := by
  obtain ⟨m,hm,mb⟩:=timed
  have nm : n=m := by exact_mod_cast exactTime.trans hm
  have cost : n≤I:= by rw [nm];exact_mod_cast mb
  constructor
  · have stepBound := Nat.mul_le_mul_right (R.length+25) (Nat.succ_le_succ cost)
    nlinarith
  · intro j hj;obtain ⟨l,hl,b⟩:=trace j hj
    rw [clear,Nat.cast_zero,zero_add] at b
    have le : ((bankRun L ω c j).cells.support.card:ℕ∞)≤(Z:ℕ∞)+5:=b.trans (add_le_add (resident l hl) le_rfl)
    exact_mod_cast le
private theorem appendZeros (start n : ℕ) :
  (appendLetters start (List.replicate n 0)).length=n ∧ ∀ i < n,(appendLetters start (List.replicate n 0))[i]?=some (.ins (start+i) 0) :=by
  induction n generalizing start with
  | zero=>simp [appendLetters]
  | succ n ih=>
    rw [List.replicate_succ,appendLetters]
    obtain ⟨len,indices⟩:=ih (start+1)
    refine ⟨by simp [len],?_⟩
    intro i hi;cases i with
    | zero=>simp
    | succ i=>simp only [List.getElem?_cons_succ];rw [indices i (by omega)];congr 2;omega
private theorem bootList (k : ℕ) : let s:=2^k;let τ:=snapshotScript k [];
  τ.length=2*s ∧ ∀ j < 2*s,τ[j]?=some (bootEdit s j) := by
  let s:=2^k;let xs:=appendLetters 0 (List.replicate s 0)
  have exactList:snapshotScript k []=xs++List.replicate s (.del 0):=by simp [snapshotScript,xs,s]
  have len:xs.length=s:=(appendZeros 0 s).1
  dsimp only;rw [exactList];refine ⟨by simp [len];change s+s=2*s;omega,?_⟩
  intro j hj;change (xs++List.replicate s (.del 0))[j]?=some (bootEdit s j);by_cases small:j < s
  · rw [List.getElem?_append_left (by omega)];simpa [bootEdit,small] using (appendZeros 0 s).2 j small
  · rw [List.getElem?_append_right (by omega),len];simp [List.getElem?_replicate,show j-s < s by omega,bootEdit,small]
private theorem sumFeeds {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem sourceSucc {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) (o : List ℕ)
    (hit:ops[j]?=some o) : stateAt R η inp ops (j+1)=(stateAt R η inp ops j).bind (fun c=>complete R η (feed c o)) :=by
  obtain ⟨bound,same⟩:=List.getElem?_eq_some_iff.mp hit
  unfold stateAt;rw [List.take_succ_eq_append_getElem bound,sumFeeds,same]
  cases stateFrom R η (complete R η (initConfig w inp)) (ops.take j) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,stateFrom];cases complete R η (feed d o) <;>rfl
private theorem finiteSource {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ)
    (s : Config w) (start:opStart R η inp ops j=some s) (finite:opTime R η inp ops j≠⊤) :∃ y,complete R η s=some y:=by
  change (match opStart R η inp ops j with | some x=>time R η x | none=>⊤)≠⊤ at finite
  rw [start] at finite;change time R η s≠⊤ at finite
  by_cases good:∃ n,IsCompleted R (run R η s n)
  · exact ⟨_,dif_pos good⟩
  · have dead:∀ j,¬IsCompleted R (run R η s j):=fun j h=>good ⟨j,h⟩
    exact (finite (by simp [time,dead])).elim

private theorem permittedBoot {w : ℕ} (R : Program) (k d : ℕ) (σ : List Op) (v : ℕ→BitVec w) (hk:1 ≤ k)
    (valid:ValidSeq σ) (enough:2*d*widthReq k σ ≤ w) (finish:lanesFinish R k d w v) :
    let s:=2^k;let τ:=snapshotScript k [];∀ j ≤ τ.length,opTime R (laneWords 0 v) [k,s] (τ.map Op.words) j≠⊤ :=by
  let A:=liveScript k σ 0
  let admissible:ScriptAdmissible k σ d w 0 A:=(canonical_replay_scripts k σ valid d w 0 enough (by omega)).1
  have restricted:RestrictedSeq k (prefixSize k σ A.start) A.history:=
    (phase_history_bounds k hk σ A.history A.start A.pivot 0 admissible.schedule admissible.activeFrom admissible.activeUntil).1
  have permitted:=finish 0 (prefixSize k σ A.start) A.history restricted admissible.width
  simpa [A,liveScript,phaseStarts,copyScript,textAt,prefixSize] using permitted
private theorem initLe (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a:=by
  induction xs generalizing a with
  | nil=>rfl
  | cons x xs ih=>exact (le_max_left a x).trans (ih _)
private theorem machineWidths (k : ℕ) (σ : List Op) (w : ℕ) (given:8*widthReq k σ ≤ w) :
    5 ≤ w ∧ k < 2^w ∧ 2*(2^k)+8 < 2^(w-1) ∧ (2^k)+7 < 2^w :=by
  let u:=widthReq k σ;let m:=maxLen k σ+maxWord σ+3
  have pos:m ≤ 2^u:=Nat.le_pow_clog (by decide : 1 < 2) m
  have zero:2^k ≤ maxLen k σ:=initLe _ _
  have three:3 ≤ m:=by dsimp [m];omega
  have two:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at pos <;>omega
  change 8*u ≤ w at given
  have stretch:2^(u+3) ≤ 2^(w-1):=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have full:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [pow_add] at stretch;norm_num at stretch
  have ksmall:k<2^k:=Nat.lt_two_pow_self;dsimp [m] at pos;omega

private def fixedBoot (R : Program) (i : ℕ) : Prop:=bootFile R i ∧ i≠81 ∧ i≠82
private theorem keptControl (R : Program) (i : ℕ) (h:fixedBoot R i):controlFile i:=by
  rcases h with ⟨⟨a,b,c,d⟩,e,f⟩;unfold controlFile;simp;omega
private theorem highControl (i : ℕ) (h:128 ≤ i):controlFile i:=by unfold controlFile;simp;omega
private structure BootReturn {w : ℕ} (R : Program) (k : ℕ) (η : ℕ→BitVec w) (loc : Label→ℕ) (seen : ℕ→ℕ→ℕ)
    (base : BankConfig w) (j : ℕ) (d : BankConfig w) (y : Config w) : Prop where
  target : d.cpu.pc=loc .liveDone
  empty : d.cpu.input=[]
  boot : d.cpu.mem Reg.booting=1
  cursor : d.cpu.mem Reg.bootCursor=BitVec.ofNat w j
  regs : ∀ i,fixedBoot R i → d.cpu.mem i=base.cpu.mem i
  fin : stateAt R η [k,2^k] ((snapshotScript k []).map Op.words) j=some y
  blocked : IsCompleted R y
  marks : SourcePCMarks d (sourceMarks R 0) R.length y.pc
  bank : ∀ i,d.cells (0,i)=y.mem i
  frame : ∀ b≠0,∀ i,d.cells (b,i)=base.cells (b,i)
  count : seen d.cpu.coinPos 0=y.coinPos
  frameCount : seen d.cpu.coinPos 1=seen base.cpu.coinPos 1

private theorem driveBoot (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (c : BankConfig w)
    (reached:∃ r,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨0,c⟩)
    (wide:2*(2^k)+8 < 2^(w-1)) (pc:c.cpu.pc=address R cap slice .runLive) (empty:c.cpu.input=[]) (role:c.cpu.mem Reg.live=0)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) (three:c.cpu.mem Reg.three=BitVec.ofNat w 3)
    (boot:c.cpu.mem Reg.booting=1) (cursor:c.cpu.mem Reg.bootCursor=0) (scale:c.cpu.mem Reg.minimum=BitVec.ofNat w (2^k))
    (marks:SourcePCMarks c (sourceMarks R 0) R.length 0) (input:JobInput c (initConfig w [k,2^k]) [k,2^k])
    (bank:∀ a,c.cells (0,a)=0) (coinPos:c.cpu.coinPos=0)
    (I E Z : ℕ) (blank : c.cells=0)
    (times:SourceJobTimes R (laneWords 0 v) k (2^k) (snapshotScript k []) I E) (mems:SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) Z)
    (fin:(∀ j ≤ (snapshotScript k []).length,opTime R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) j≠⊤) ∨ forwardRead (program R cap slice) ω c) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
    ∃ t y,let d:=bankRun L ω c t;d.cpu.pc=loc .launch ∧ d.cpu.input=[] ∧ d.cpu.mem Reg.booting=0 ∧
      (∀ i,fixedBoot R i → d.cpu.mem i=c.cpu.mem i) ∧
      stateAt R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) (snapshotScript k []).length=some y ∧ IsCompleted R y ∧
      SourcePCMarks d (sourceMarks R 0) R.length y.pc ∧ (∀ i,d.cells (0,i)=y.mem i) ∧
      (∀ b≠0,∀ i,d.cells (b,i)=c.cells (b,i)) ∧ seen d.cpu.coinPos 0=y.coinPos ∧ seen d.cpu.coinPos 1=0 ∧
      (∀ a ≤ t,¬BankCompleted L (bankRun L ω c a)) ∧ t≤(R.length+50)*((I+1)+(snapshotScript k []).length*(E+1))+16 ∧
      ∀ a≤t,(bankRun L ω c a).cells.support.card≤Z+21 :=by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let η:=laneWords 0 v
  let s:=2^k;let τ:=snapshotScript k [];let inp:List ℕ:=[k,s];let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
  let tick:=hostTick L (σ.map Op.words) last ω;let init:=initialCursor w k
  have atLabel:∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?:=(linked R cap slice).2
  have hostAt (t : ℕ) (openNow:¬BankCompleted L (bankRun L ω c t)):∃ z,tick^[z] init=⟨0,bankRun L ω c t⟩:=by
    obtain ⟨z,h⟩:=reached;refine ⟨t+z,?_⟩;rw [Function.iterate_add_apply,h];exact hostUntil L ω _ last 0 c t (fun j hj=>noEarly L ω c t openNow j hj.le)
  have high:sourceMarks R 0=128:=by simp [sourceMarks]
  have len:τ.length=2*s:=(bootList k).1
  have zeroCount (b : ℕ):seen c.cpu.coinPos b=0:=by rw [coinPos];rfl
  have memBound (index : ℕ) (valid:index≤τ.length) (st:Config w) (hs:opStart R η inp (τ.map Op.words) index=some st)
      (n : ℕ) (et:(n:ℕ∞)=time R η st) (l : ℕ) (hl:l≤n) : usedCells (run R η st l)≤(Z:ℕ∞) := by
    obtain ⟨m,eq,le⟩:=mems index valid st hs l (et ▸ (by exact_mod_cast hl : (l:ℕ∞)≤(n:ℕ∞)))
    rw [eq];exact_mod_cast (show m≤Z by exact_mod_cast le)
  have noStart:otherBankCells c 0=0:=noOthers c (fun _ _ _=>by rw [blank];rfl)
  let fuel:=fun j=>(R.length+50)*((I+1)+j*(E+1))
  have run (j : ℕ) (within:j≤τ.length):∃ t y,BootReturn R k η loc seen c j (bankRun L ω c t) y ∧ t≤fuel j ∧ (bankRun L ω c t).cells.support.card≤Z+5 ∧ ∀a≤t,(bankRun L ω c a).cells.support.card≤Z+21:=by
    induction j with
    | zero=>
      have can:(∃ y,complete R η (initConfig w inp)=some y) ∨ forwardRead L ω c:=by
        rcases fin with allowed|physical
        · exact Or.inl (finiteSource R η inp (τ.map Op.words) 0 (initConfig w inp) rfl (allowed 0 within))
        · exact Or.inr physical
      obtain ⟨t,y,hp,ih,hy,sy,_,marks,rep,fr,keep,cnt,other,_,n,et,bt,prefixCost⟩:=bootJob linked scan oneStep jobs R cap slice k σ last ω v paired c (initConfig w inp) inp reached (by omega) pc empty role one zero marks input bank (zeroCount 0) can
      change complete R η (initConfig w inp)=some y at hy
      have before:stateAt R η inp (τ.map Op.words) 0=some y:=by unfold stateAt;rw [List.take_zero,hy];rfl
      have priced:=charge L R ω η c (initConfig w inp) n t I Z et times.1 (memBound 0 within _ rfl n et) noStart bt prefixCost
      refine ⟨t,y,?_,by simp only [fuel,Nat.zero_mul,Nat.add_zero];have g:=priced.1;omega,priced.2 _ le_rfl,fun a ha=>(priced.2 _ ha).trans (by omega)⟩
      refine ⟨hp,ih,(keep 81 (by unfold bootFile;omega)).trans boot,(keep 82 (by unfold bootFile;omega)).trans cursor,
        fun i h=>keep i h.1,before,sy,marks,rep,fr,cnt,other 1 (by decide)⟩
    | succ j ih=>
      have early:j < τ.length:=by omega
      obtain ⟨t,y,current,paid,bound,peaks⟩:=ih early.le
      let a:=bankRun L ω c t
      let op:=bootEdit s j
      have real:τ[j]?=some op:=(bootList k).2 j (by omega)
      have code:(τ.map Op.words)[j]?=some op.words:=by simp [List.getElem?_map,real]
      have small:j < 2*s:=by omega
      have keep (i:ℕ) (h:fixedBoot R i):a.cpu.mem i=c.cpu.mem i:=current.regs i h
      have c4:a.cpu.mem 4=1:=(keep 4 (by unfold fixedBoot bootFile;omega)).trans one
      have c5:a.cpu.mem 5=0:=(keep 5 (by unfold fixedBoot bootFile;omega)).trans zero
      have c2:a.cpu.mem Reg.two=BitVec.ofNat w 2:=(keep _ (by unfold fixedBoot bootFile Reg.two;omega)).trans two
      have c3:a.cpu.mem Reg.three=BitVec.ofNat w 3:=(keep _ (by unfold fixedBoot bootFile Reg.three;omega)).trans three
      have cs:a.cpu.mem Reg.minimum=BitVec.ofNat w s:=(keep _ (by unfold fixedBoot bootFile Reg.minimum;omega)).trans scale
      obtain ⟨u,uTime,empty',_,pos,cells,frame,openPath,driver⟩:=bootControl R cap slice loc L atLabel ω a s j small.le wide current.target current.empty c4 c5 c2 c3 current.boot current.cursor cs
      rw [if_pos small] at driver;obtain ⟨go,booted,cur,header⟩:=driver
      let x:=bankRun L ω a u
      have both:bankRun L ω c (t+u)=x:=runAdd L ω c t u
      have openX:¬BankCompleted L x:=openPath u le_rfl
      have occurs:∃ z,tick^[z] init=⟨0,x⟩:=both▸hostAt (t+u) (both▸openX)
      have know (i:ℕ) (h:fixedBoot R i):x.cpu.mem i=c.cpu.mem i:=(frame i (keptControl R i h)).trans (keep i h)
      have marks':SourcePCMarks x (sourceMarks R 0) R.length y.pc:=fun i hi=>(frame _ (highControl _ (by rw [high];omega))).trans (current.marks i hi)
      have cells':∀ i,x.cells (0,i)=y.mem i:=by intro i;change (bankRun L ω a u).cells (0,i)=_;rw [cells];exact current.bank i
      have pos':x.cpu.coinPos=a.cpu.coinPos:=pos
      have count':seen x.cpu.coinPos 0=y.coinPos:=by rw [pos'];exact current.count
      have can:(∃ z,complete R η (feed y op.words)=some z) ∨ forwardRead L ω x:=by
        rcases fin with allowed|physical
        · have opStart':opStart R η inp (τ.map Op.words) (j+1)=some (feed y op.words):=by
            have done:stateAt R η inp (τ.map Op.words) j=some y:=current.fin
            simp [opStart,done,code]
          exact Or.inl (finiteSource R η inp (τ.map Op.words) (j+1) (feed y op.words) opStart' (allowed _ within))
        · exact Or.inr (both▸inheritRead L ω c (t+u) (both▸openX) physical)
      obtain ⟨z,newY,newPc,newEmpty,completed,blocked,_,newMarks,newBank,newFr,newReg,newCount,sameCounts,_,n,et,zt,zpeak⟩:=bootJob linked scan oneStep jobs R cap slice k σ last ω v paired x (feed y op.words) op.words occurs (by omega) go empty' ((know _ (by unfold fixedBoot bootFile Reg.live;omega)).trans role) ((know _ (by unfold fixedBoot bootFile;omega)).trans one) ((know _ (by unfold fixedBoot bootFile;omega)).trans zero) marks' (header y) cells' count' can
      let d:=bankRun L ω x z
      have final:bankRun L ω c ((t+u)+z)=d:=by rw [runAdd,both]
      have sx:opStart R η inp (τ.map Op.words) (j+1)=some (feed y op.words):=by
        have st:stateAt R η inp (τ.map Op.words) j=some y:=current.fin
        simp [opStart,st,code]
      have editTrue:keepsOp false op=true :=by dsimp [op,bootEdit];split <;>rfl
      have priceBase:=times.2 j _ real editTrue
      change LeReal (opTime R η inp (τ.map Op.words) (j+1)) E at priceBase
      rw [opTime,sx] at priceBase
      have otherX:otherBankCells x 0=0:=noOthers x (fun b hb l=>by change (bankRun L ω a u).cells (b,l)=_;rw [cells,current.frame b hb l,blank];rfl)
      have priced:=charge L R ω η x (feed y op.words) n z E Z et priceBase (memBound _ within _ sx n et) otherX zt zpeak
      have combineCost:(t+u)+z≤fuel (j+1):=by
        dsimp [fuel] at paid ⊢
        rw [Nat.add_mul j 1,Nat.one_mul,←Nat.add_assoc,Nat.mul_add]
        omega
      refine ⟨(t+u)+z,newY,?_,combineCost,by rw [final];exact priced.2 _ le_rfl,?_⟩
      case refine_2=>
        intro l hl
        by_cases f:l≤t
        · exact peaks l f
        · rw [show l=t+(l-t) by omega,runAdd]
          by_cases g:l-t≤u
          · have grow:=growRun L ω a (l-t)
            change a.cells.support.card≤Z+5 at bound
            change (bankRun L ω a (l-t)).cells.support.card≤Z+21
            omega
          · rw [show l-t=u+(l-t-u) by omega,runAdd]
            exact (priced.2 (l-t-u) (by omega)).trans (by omega)
      rw [final]
      refine ⟨newPc,newEmpty,(newReg 81 (by unfold bootFile;omega)).trans booted,(newReg 82 (by unfold bootFile;omega)).trans cur,
        fun i hi=>(newReg i hi.1).trans (know i hi),?_,blocked,newMarks,newBank,?_,newCount,?_⟩
      · change stateAt R η inp (τ.map Op.words) (j+1)=some newY
        rw [sourceSucc R η inp _ j op.words code,current.fin,Option.bind_some];exact completed
      · intro b hb i;have n:=newFr b hb i;change d.cells (b,i)=(bankRun L ω a u).cells (b,i) at n;rw [cells] at n;exact n.trans (current.frame b hb i)
      · have f:=sameCounts 1 (by decide);change seen d.cpu.coinPos 1=seen x.cpu.coinPos 1 at f;rw [pos'] at f;exact f.trans current.frameCount
  obtain ⟨t,y,current,paid,bound,peaks⟩:=run τ.length le_rfl
  let a:=bankRun L ω c t
  have keep (i:ℕ) (h:fixedBoot R i):a.cpu.mem i=c.cpu.mem i:=current.regs i h
  have c4:a.cpu.mem 4=1:=(keep 4 (by unfold fixedBoot bootFile;omega)).trans one
  have c5:a.cpu.mem 5=0:=(keep 5 (by unfold fixedBoot bootFile;omega)).trans zero
  have c2:a.cpu.mem Reg.two=BitVec.ofNat w 2:=(keep _ (by unfold fixedBoot bootFile Reg.two;omega)).trans two
  have c3:a.cpu.mem Reg.three=BitVec.ofNat w 3:=(keep _ (by unfold fixedBoot bootFile Reg.three;omega)).trans three
  have cs:a.cpu.mem Reg.minimum=BitVec.ofNat w s:=(keep _ (by unfold fixedBoot bootFile Reg.minimum;omega)).trans scale
  obtain ⟨u,uTime,empty',_,pos,cells,frame,openPath,driver⟩:=bootControl R cap slice loc L atLabel ω a s τ.length (by omega) wide current.target current.empty c4 c5 c2 c3 current.boot current.cursor cs
  rw [if_neg (by omega:¬τ.length < 2*s)] at driver
  let d:=bankRun L ω a u
  have both:bankRun L ω c (t+u)=d:=runAdd L ω c t u
  refine ⟨t+u,y,?_⟩;dsimp only;rw [both]
  refine ⟨driver.1,empty',driver.2,fun j h=>(frame j (keptControl R j h)).trans (keep j h),current.fin,current.blocked,?_,?_,?_,?_,?_,noEarly L ω c (t+u) (both▸openPath u le_rfl),by change t+u≤fuel τ.length+16;omega,?_⟩
  · intro j hj;exact (frame _ (highControl _ (by rw [high];omega))).trans (current.marks j hj)
  · intro j;change (bankRun L ω a u).cells (0,j)=_;rw [cells];exact current.bank j
  · intro b hb j;change (bankRun L ω a u).cells (b,j)=_;rw [cells];exact current.frame b hb j
  · change seen (bankRun L ω a u).cpu.coinPos 0=_;rw [pos];exact current.count
  · change seen (bankRun L ω a u).cpu.coinPos 1=_;rw [pos];exact current.frameCount.trans (zeroCount 1)

  · intro j hj;by_cases f:j≤t
    · exact peaks j f
    · rw [show j=t+(j-t) by omega,runAdd]
      have grow:=growRun L ω a (j-t)
      change a.cells.support.card≤Z+5 at bound
      change (bankRun L ω a (j-t)).cells.support.card≤Z+21
      omega
private def fixedHeader (k : ℕ) : List (ℕ×ℕ) :=
  [(3,0),(4,1),(5,0),(32,0),(33,phaseLength (2^k)),(34,2^k),(41,0),(42,1),(43,2),(47,2^k),
    (66,1),(67,0),(80,k),(84,2),(85,3),(86,5),(87,7),(95,0),(96,0),(114,131072)]
private def Header {w : ℕ} (k : ℕ) (u : BankConfig w) : Prop:=∀ r n,(r,n)∈fixedHeader k → u.cpu.mem r=BitVec.ofNat w n
private theorem fixedHeaderFile (R : Program) (k r n : ℕ) (h:(r,n)∈fixedHeader k) :fixedBoot R r:=by
  simp [fixedHeader] at h;rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>unfold fixedBoot bootFile <;>omega
private def initialValues (k cap slice w : ℕ) : List (ℕ×ℕ) :=
  let s:=2^k;let stride:=2^(w-5);
  [(4,1),(80,k),(84,2),(85,3),(86,5),(87,7),(88,8),(83,cap),(101,slice),(114,131072)]++
    [(34,s),(47,s),(33,s+7),(33,phaseLength s),(36,1),(37,0),(38,cap),(45,7),(46,8),(41,0),(42,1),(43,2),(66,1),(67,0),(51,0),(52,1),(115,2^w-1),(89,stride-1),(89,stride),(90,stride),(91,2*stride),(92,3*stride),(93,4*stride),(94,5*stride),(81,1),(16,k),(17,s),(21,2),(20,0)]
private theorem headerFromValues {w : ℕ} (R : Program) (k cap slice : ℕ) (u : BankConfig w)
    (file : ∀ i,u.cpu.mem i=if 128 ≤ i ∧ i < 128+R.length then (if i=128 then 0-1 else 0) else BitVec.ofNat w (((initialValues k cap slice w).reverse.lookup i).getD 0)) :
    Header k u ∧ u.cpu.mem Reg.booting=1 ∧ u.cpu.mem Reg.bootCursor=0 :=by
  have low (i : ℕ) (hi:i < 128) : u.cpu.mem i=BitVec.ofNat w (((initialValues k cap slice w).reverse.lookup i).getD 0):=by rw [file,if_neg (by omega)]
  refine ⟨?_,low 81 (by decide),low 82 (by decide)⟩
  intro r n row;simp [fixedHeader] at row
  rcases row with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,rfl⟩ <;>exact low _ (by decide)

theorem solution (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ ≤ w)
    (I E Z : ℕ) (times : SourceJobTimes R (laneWords 0 v) k (2^k) (snapshotScript k []) I E)
    (mems : SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) Z) :
    let L:=program R cap slice;let root:=bankInit w [k];let loc:=address R cap slice
    ∃ t,BankCompleted L (bankRun L ω root t) ∧ (∀j<t,¬BankCompleted L (bankRun L ω root j)) ∧
      t≤(block R cap slice loc .start).length+(R.length+50)*((I+1)+2*(2^k)*(E+1))+416+R.length+5*k ∧
      ∀j≤t,(bankRun L ω root j).cells.support.card≤Z+31 := by
  classical
  intro L root loc
  let s:=2^k
  let a:=(block R cap slice loc .start).length;let z:=bankRun L ω root a
  obtain ⟨widthW,kW,wider,sW⟩:=machineWidths k σ w width
  obtain ⟨hp,he,_,hpos,file,marks,words,initialPath⟩:=native_fifo_bootstrap linked R cap slice w k widthW kW sW ω
  have atZ:z.cpu.pc=loc .runLive:=hp
  have zeroCells:z.cells=0:=(initialPath a le_rfl).1
  obtain ⟨header,isBoot,zeroCursor⟩:=headerFromValues R k cap slice z file
  have inside:∃ t,(hostTick L (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨0,z⟩:=⟨a,hostUntil L ω _ last 0 root a (fun j hj=>(initialPath j hj.le).2)⟩
  have tau : (snapshotScript k []).length=2*s:=(bootList k).1
  have eligible : ∀j≤(snapshotScript k []).length,opTime R (laneWords 0 v) [k,s] ((snapshotScript k []).map Op.words) j≠⊤ := by
    intro j allowed
    cases j with
    | zero=>obtain ⟨m,eq,_⟩:=times.1;rw [eq];simp
    | succ j=>
      have hit: (snapshotScript k [])[j]?=some (bootEdit s j):=(bootList k).2 j (by omega)
      have good:keepsOp false (bootEdit s j)=true:=by unfold bootEdit;split <;>rfl
      obtain ⟨m,eq,_⟩:=times.2 j _ hit good;rw [eq];simp
  obtain ⟨b,y,ep,empty,clear,frame,script,blocked,livePC,liveMem,fr,coins,unused,never,bt,bs⟩:=driveBoot linked scan oneStep jobs R cap slice k σ last ω v paired z inside wider hp he (header 41 0 (by simp [fixedHeader])) (header 4 1 (by simp [fixedHeader])) (header 5 0 (by simp [fixedHeader])) (header 84 2 (by simp [fixedHeader])) (header 85 3 (by simp [fixedHeader])) isBoot zeroCursor (header 34 s (by simp [fixedHeader,s])) marks words (fun i=>by rw [zeroCells];rfl) hpos I E Z zeroCells times mems (Or.inl eligible)
  let u:=bankRun L ω z b
  have hu:Header k u:=fun r n row=>(frame r (fixedHeaderFile R k r n row)).trans (header r n row)
  have emptyBank (j : ℕ) (hj:j≠0) (i : ℕ):u.cells (j,i)=0:=by have f:=fr j hj i;change u.cells (j,i)=z.cells (j,i) at f;rw [zeroCells] at f;exact f
  have sPow:2^Nat.clog 2 s=s:=by dsimp [s];rw [Nat.clog_pow 2 k (by decide : 1<2)]
  have scale:u.cpu.mem Reg.scale=BitVec.ofNat w s:=hu _ _ (by simp [fixedHeader,s])
  have frozen:u.cpu.mem Reg.frozenCount=0:=hu 95 0 (by simp [fixedHeader])
  have bg:u.cpu.mem Reg.background=1:=hu 42 1 (by simp [fixedHeader])
  have ret:u.cpu.mem Reg.retired=2:=hu 43 2 (by simp [fixedHeader])
  have one:u.cpu.mem Reg.one=1:=hu 4 1 (by simp [fixedHeader])
  have zero:u.cpu.mem Reg.zero=0:=hu 5 0 (by simp [fixedHeader])
  obtain ⟨r,rt,wait,inp,_,pos,state,res,prior,done⟩:=native_fifo_phase_launch linked R cap slice w ω u false 0 s 1 2 ep one zero scale bg ret frozen
    (by omega) (by simpa using (by omega : 1<2^(w-1))) (by rw [sPow];change 2^k<2^(w-1);omega)
  have closed:=done.mpr empty
  let endState:=bankRun L ω u r
  have half:bankRun L ω root (a+b)=u:=runAdd L ω root a b
  have whole:bankRun L ω root ((a+b)+r)=endState:=by rw [runAdd,half]
  have early:∀ j<(a+b)+r,¬BankCompleted L (bankRun L ω root j):=by
    intro j hj;by_cases before:j ≤ a+b
    · have working:¬BankCompleted L u:=never b le_rfl
      exact noEarly L ω root (a+b) (half▸working) j before
    · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le (by omega:a+b ≤ j)
      rw [hn,runAdd,half];exact prior n (by omega)
  refine ⟨(a+b)+r,whole ▸ closed,early,?_,?_⟩
  · have cg:Nat.clog 2 s=k:=by dsimp [s];rw [Nat.clog_pow 2 k (by decide:1<2)]
    rw [tau] at bt
    simp [cg] at rt
    change a+b+r≤a+(R.length+50)*((I+1)+2*s*(E+1))+416+R.length+5*k;omega
  · intro j hj
    by_cases first:j≤a
    · have h:=(initialPath j first).1;rw [h];simp
    · rw [show j=a+(j-a) by omega,runAdd]
      by_cases middle:j-a≤b
      · exact (bs (j-a) middle).trans (by omega)
      · rw [show j-a=b+(j-a-b) by omega,runAdd]
        have toEnd:=res (j-a-b) (by omega)
        change (bankRun L ω u (j-a-b)).cells.support.card≤u.cells.support.card+10 at toEnd
        have base: u.cells.support.card≤Z+21:=bs b le_rfl
        change (bankRun L ω u (j-a-b)).cells.support.card≤Z+31
        omega
