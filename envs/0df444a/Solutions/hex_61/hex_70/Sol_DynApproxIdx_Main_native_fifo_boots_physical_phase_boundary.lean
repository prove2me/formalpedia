-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_boots_physical_phase_boundary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:24:58.9234+00:00
-- url     : https://prove2.me/submissions/f4f601c2-38f9-4667-a608-4d1f99d9db4a

import Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary
import Theorems.hex_8a.hex_ff.Thm_DynApproxIdx_Main_native_fifo_initial_snapshot_and_retirement
import Theorems.hex_eb.hex_e9.Thm_DynApproxIdx_Main_native_fifo_starts_snapshot_history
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
      seen d.cpu.coinPos 0=y.coinPos ∧ (∀ b≠0,seen d.cpu.coinPos b=seen c.cpu.coinPos b) ∧ ∀ u ≤ t,¬BankCompleted L (bankRun L ω c u) :=by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let η:=laneWords 0 v
  let tick:=hostTick L (σ.map Op.words) last ω;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
  have labels:∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?:=(linked R cap slice).2
  obtain ⟨a,_,_,hp,input,out,pos,cells,regs⟩:=selectLive L loc 0 (labels .runLive) ω c pc role one wide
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
  obtain ⟨u,_,_,ep,inp,wrote,cpos,markY,bankY,fr,fregs,_⟩:=behavior.1 n completeY early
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
  · exact noEarly L ω c (a+u) (both▸dopen)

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
    (fin:(∀ j ≤ (snapshotScript k []).length,opTime R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) j≠⊤) ∨ forwardRead (program R cap slice) ω c) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
    ∃ t y,let d:=bankRun L ω c t;d.cpu.pc=loc .launch ∧ d.cpu.input=[] ∧ d.cpu.mem Reg.booting=0 ∧
      (∀ i,fixedBoot R i → d.cpu.mem i=c.cpu.mem i) ∧
      stateAt R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) (snapshotScript k []).length=some y ∧ IsCompleted R y ∧
      SourcePCMarks d (sourceMarks R 0) R.length y.pc ∧ (∀ i,d.cells (0,i)=y.mem i) ∧
      (∀ b≠0,∀ i,d.cells (b,i)=c.cells (b,i)) ∧ seen d.cpu.coinPos 0=y.coinPos ∧ seen d.cpu.coinPos 1=0 ∧
      ∀ a ≤ t,¬BankCompleted L (bankRun L ω c a) :=by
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
  have run (j : ℕ) (within:j≤τ.length):∃ t y,BootReturn R k η loc seen c j (bankRun L ω c t) y:=by
    induction j with
    | zero=>
      have can:(∃ y,complete R η (initConfig w inp)=some y) ∨ forwardRead L ω c:=by
        rcases fin with allowed|physical
        · exact Or.inl (finiteSource R η inp (τ.map Op.words) 0 (initConfig w inp) rfl (allowed 0 within))
        · exact Or.inr physical
      obtain ⟨t,y,hp,ih,hy,sy,_,marks,rep,fr,keep,cnt,other,_⟩:=bootJob linked scan oneStep jobs R cap slice k σ last ω v paired c (initConfig w inp) inp reached (by omega) pc empty role one zero marks input bank (zeroCount 0) can
      change complete R η (initConfig w inp)=some y at hy
      have before:stateAt R η inp (τ.map Op.words) 0=some y:=by unfold stateAt;rw [List.take_zero,hy];rfl
      refine ⟨t,y,hp,ih,(keep 81 (by unfold bootFile;omega)).trans boot,(keep 82 (by unfold bootFile;omega)).trans cursor,
        fun i h=>keep i h.1,before,sy,marks,rep,fr,cnt,other 1 (by decide)⟩
    | succ j ih=>
      have early:j < τ.length:=by omega
      obtain ⟨t,y,current⟩:=ih early.le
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
      obtain ⟨u,_,empty',_,pos,cells,frame,openPath,driver⟩:=bootControl R cap slice loc L atLabel ω a s j small.le wide current.target current.empty c4 c5 c2 c3 current.boot current.cursor cs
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
      obtain ⟨z,newY,newPc,newEmpty,completed,blocked,_,newMarks,newBank,newFr,newReg,newCount,sameCounts,_⟩:=bootJob linked scan oneStep jobs R cap slice k σ last ω v paired x (feed y op.words) op.words occurs (by omega) go empty' ((know _ (by unfold fixedBoot bootFile Reg.live;omega)).trans role) ((know _ (by unfold fixedBoot bootFile;omega)).trans one) ((know _ (by unfold fixedBoot bootFile;omega)).trans zero) marks' (header y) cells' count' can
      let d:=bankRun L ω x z
      have final:bankRun L ω c ((t+u)+z)=d:=by rw [runAdd,both]
      refine ⟨(t+u)+z,newY,?_⟩;rw [final]
      refine ⟨newPc,newEmpty,(newReg 81 (by unfold bootFile;omega)).trans booted,(newReg 82 (by unfold bootFile;omega)).trans cur,
        fun i hi=>(newReg i hi.1).trans (know i hi),?_,blocked,newMarks,newBank,?_,newCount,?_⟩
      · change stateAt R η inp (τ.map Op.words) (j+1)=some newY
        rw [sourceSucc R η inp _ j op.words code,current.fin,Option.bind_some];exact completed
      · intro b hb i;have n:=newFr b hb i;change d.cells (b,i)=(bankRun L ω a u).cells (b,i) at n;rw [cells] at n;exact n.trans (current.frame b hb i)
      · have f:=sameCounts 1 (by decide);change seen d.cpu.coinPos 1=seen x.cpu.coinPos 1 at f;rw [pos'] at f;exact f.trans current.frameCount
  obtain ⟨t,y,current⟩:=run τ.length le_rfl
  let a:=bankRun L ω c t
  have keep (i:ℕ) (h:fixedBoot R i):a.cpu.mem i=c.cpu.mem i:=current.regs i h
  have c4:a.cpu.mem 4=1:=(keep 4 (by unfold fixedBoot bootFile;omega)).trans one
  have c5:a.cpu.mem 5=0:=(keep 5 (by unfold fixedBoot bootFile;omega)).trans zero
  have c2:a.cpu.mem Reg.two=BitVec.ofNat w 2:=(keep _ (by unfold fixedBoot bootFile Reg.two;omega)).trans two
  have c3:a.cpu.mem Reg.three=BitVec.ofNat w 3:=(keep _ (by unfold fixedBoot bootFile Reg.three;omega)).trans three
  have cs:a.cpu.mem Reg.minimum=BitVec.ofNat w s:=(keep _ (by unfold fixedBoot bootFile Reg.minimum;omega)).trans scale
  obtain ⟨u,_,empty',_,pos,cells,frame,openPath,driver⟩:=bootControl R cap slice loc L atLabel ω a s τ.length (by omega) wide current.target current.empty c4 c5 c2 c3 current.boot current.cursor cs
  rw [if_neg (by omega:¬τ.length < 2*s)] at driver
  let d:=bankRun L ω a u
  have both:bankRun L ω c (t+u)=d:=runAdd L ω c t u
  refine ⟨t+u,y,?_⟩;dsimp only;rw [both]
  refine ⟨driver.1,empty',driver.2,fun j h=>(frame j (keptControl R j h)).trans (keep j h),current.fin,current.blocked,?_,?_,?_,?_,?_,noEarly L ω c (t+u) (both▸openPath u le_rfl)⟩
  · intro j hj;exact (frame _ (highControl _ (by rw [high];omega))).trans (current.marks j hj)
  · intro j;change (bankRun L ω a u).cells (0,j)=_;rw [cells];exact current.bank j
  · intro b hb j;change (bankRun L ω a u).cells (b,j)=_;rw [cells];exact current.frame b hb j
  · change seen (bankRun L ω a u).cpu.coinPos 0=_;rw [pos];exact current.count
  · change seen (bankRun L ω a u).cpu.coinPos 1=_;rw [pos];exact current.frameCount.trans (zeroCount 1)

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
private theorem same {w} (R : Program) (u : Image w) (s r : ℕ) (bg ret : Fin 3)
    (sr : r∈([3,4,5,32,33,41,42,43,47,66,67,81,84,96]:List ℕ)) : (result R false u 0 s bg ret).mem r=u.mem r :=by
  change (post R (afterSeed u 0 s) bg ret).mem r=_
  simp at sr
  rcases sr with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;>
    rw [postLow _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),afterRead _ _ _ _ (by decide),launchLow _ _ (by decide)]
end Low

private def fixedHeader (k : ℕ) : List (ℕ×ℕ) :=
  [(3,0),(4,1),(5,0),(32,0),(33,phaseLength (2^k)),(34,2^k),(41,0),(42,1),(43,2),(47,2^k),
    (66,1),(67,0),(80,k),(84,2),(85,3),(86,5),(87,7),(95,0),(96,0),(114,131072)]
private def Header {w : ℕ} (k : ℕ) (u : BankConfig w) : Prop:=∀ r n,(r,n)∈fixedHeader k → u.cpu.mem r=BitVec.ofNat w n
private theorem fixedHeaderFile (R : Program) (k r n : ℕ) (h:(r,n)∈fixedHeader k) :fixedBoot R r:=by
  simp [fixedHeader] at h;rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>unfold fixedBoot bootFile <;>omega
private theorem emptyCount {w : ℕ} (u : LaunchImage.Image w) (b : ℕ) (h:∀ i,u.cells (b,i)=0) :u.bankCount b=0:=by
  have gone:u.cells.support.filter (fun x=>x.1=b)=∅:=by
    apply Finset.filter_eq_empty_iff.mpr
    rintro ⟨j,i⟩ member equal;change j=b at equal;subst j;exact (Finsupp.mem_support_iff.mp member) (h i)
  simp [LaunchImage.Image.bankCount,gone]

private def InitialLane {w : ℕ} (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) (v : ℕ→BitVec w) (c : BankConfig w) : Prop :=
  LaneBank R 1 (fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen) 1 c (initConfig w [k,2^k])
private theorem initialLaunch (linked : LinkedProgramSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ)
    {w : ℕ} (ω v : ℕ→BitVec w) (c : BankConfig w) (y : Config w) (wide:2*(2^k)+8 < 2^(w-1))
    (pc:c.cpu.pc=address R cap slice .launch) (empty:c.cpu.input=[]) (stopped:c.cpu.mem Reg.booting=0)
    (header:Header k c) (source:stateAt R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) (snapshotScript k []).length=some y)
    (blocked:IsCompleted R y) (marks:SourcePCMarks c (sourceMarks R 0) R.length y.pc) (bank:∀ i,c.cells (0,i)=y.mem i)
    (fr:∀ j≠0,∀ i,c.cells (j,i)=0)
    (count:(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v c.cpu.coinPos).seen 0=y.coinPos)
    (background:(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v c.cpu.coinPos).seen 1=0) :
    let L:=program R cap slice;
    ∃ t,let d:=bankRun L ω c t;BankCompleted L d ∧ (∀ a < t,¬ BankCompleted L (bankRun L ω c a)) ∧
      LaneBoundary R cap slice k σ last 0 v d ∧ InitialLane R cap slice k σ last v d :=by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let s:=2^k;let q:=phaseLength s;let u:=LaunchImage.view c
  have sPow:2^Nat.clog 2 s=s:=by dsimp [s];rw [Nat.clog_pow 2 k (by decide : 1 < 2)]
  have wfit:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have small:q < 2^w:=by change (2^k+7)/8 < 2^w;omega
  have mz:u.bankCount 2=0:=emptyCount u 2 (fr 2 (by decide))
  have get (r n : ℕ) (h:(r,n)∈fixedHeader k):u.mem r=BitVec.ofNat w n:=header r n h
  have one:u.mem Reg.one=1:=get 4 1 (by simp [fixedHeader]);have zero:u.mem Reg.zero=0:=get 5 0 (by simp [fixedHeader])
  have two:u.mem Reg.two=2:=get 84 2 (by simp [fixedHeader]);have five:u.mem Reg.five=5:=get 86 5 (by simp [fixedHeader])
  have seven:u.mem Reg.seven=7:=get 87 7 (by simp [fixedHeader]);have work:u.mem Reg.workFactor=BitVec.ofNat w 131072:=get 114 _ (by simp [fixedHeader])
  have scale:u.mem Reg.scale=BitVec.ofNat w s:=get 47 _ (by simp [fixedHeader,s]);have frozen:u.mem Reg.frozenCount=0:=get 95 0 (by simp [fixedHeader])
  have length:u.mem 3=0:=get 3 0 (by simp [fixedHeader]);have rounds:u.mem Reg.rounds=BitVec.ofNat w q:=get 33 _ (by simp [fixedHeader,s,q])
  have bg:u.mem Reg.background=1:=get 42 1 (by simp [fixedHeader]);have ret:u.mem Reg.retired=2:=get 43 2 (by simp [fixedHeader])
  obtain ⟨t,_,wait,inp,_,pos,state,_,openNow,done⟩:=native_fifo_phase_launch linked R cap slice w ω c false 0 s 1 2 pc one zero scale bg ret frozen (by omega) (by simpa using (by omega : 1 < 2^(w-1))) (by rw [sPow];change 2^k < 2^(w-1);omega)
  let d:=bankRun L ω c t;let result:=LaunchImage.result R false u 0 s 1 2
  have exactState:LaunchImage.view d=result:=state
  have mem (r : ℕ):d.cpu.mem r=result.mem r:=congrArg (fun x:LaunchImage.Image w=>x.mem r) exactState
  have cells (b a : ℕ):d.cells (b,a)=result.cells (b,a):=congrArg (fun x:LaunchImage.Image w=>x.cells (b,a)) exactState
  have low (r : ℕ) (h:r∈([3,4,5,32,33,41,42,43,47,66,67,81,84,96]:List ℕ)):d.cpu.mem r=c.cpu.mem r:=(mem r).trans (Low.same R u s r 1 2 h)
  obtain ⟨_,_,len0,snap,_,head,tail,_,ready,_,bgTag,bgPos,_,bg2,_,bgMarks,liveFrame,storage⟩:=native_fifo_phase_launch_values R w u false 0 s 0 q 1 2 one zero two five seven work rounds frozen scale length (by omega) small (by change u.bankCount 2 < 2^w;rw [mz];positivity)
  have unchanged (b a : ℕ) (h:b≠snapshotBank):d.cells (b,a)=c.cells (b,a):=by
    have g:=storage b a;rw [if_neg h] at g;exact (cells b a).trans g
  have liveMark:SourcePCMarks d (sourceMarks R 0) R.length y.pc:=by
    intro j hj;have markLoc:sourceMarks R 0+j=128+j:=by simp [sourceMarks]
    have f:=liveFrame (sourceMarks R 0+j) (by rw [markLoc];omega) (by simp only [sourceMarks,workerMarks,Fin.val_zero,Nat.zero_mul,Nat.add_zero];omega) (by simp only [sourceMarks,Fin.val_zero,Fin.val_one,Nat.zero_mul,Nat.one_mul,Nat.add_zero];omega)
    exact ((mem _).trans f).trans (marks j hj)
  have storeZero (b a : ℕ) (h:b≠0) (h3:b≠snapshotBank):d.cells (b,a)=0:=(unchanged b a h3).trans (fr b h a)
  have pos':d.cpu.coinPos=c.cpu.coinPos:=pos
  have dEmpty:d.cpu.input=[]:=inp.trans empty
  have baseSize:prefixSize k σ 0=s:=by simp [prefixSize,textAt,s]
  have fresh:InitialLane R cap slice k σ last v d:=by
    refine ⟨fun i hi=>(mem _).trans (bgMarks i hi),fun i=>storeZero 1 i (by decide) (by decide),?_⟩
    change (virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v d.cpu.coinPos).seen 1=0
    rw [pos'];exact background
  refine ⟨t,done.mpr empty,openNow,?_,fresh⟩
  unfold LaneBoundary
  dsimp only [onlineReplay,List.take_zero,List.foldl_nil,replayInitial,ReplayController.initial]
  refine ⟨wait,dEmpty,(low 81 (by decide)).trans stopped,(low 4 (by decide)).trans one,(low 5 (by decide)).trans zero,(low 84 (by decide)).trans two,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨(low 32 (by decide)).trans (get 32 0 (by simp [fixedHeader])),(low 33 (by decide)).trans rounds,(low 41 (by decide)).trans (get 41 0 (by simp [fixedHeader])),(low 42 (by decide)).trans bg,(low 43 (by decide)).trans ret,(low 47 (by decide)).trans scale⟩
  · exact (low 3 (by decide)).trans length
  · exact (mem _).trans len0
  · exact (low 96 (by decide)).trans (get _ 0 (by simp [fixedHeader]))
  · exact (mem _).trans snap
  · refine ⟨0,(mem _).trans head,(mem _).trans tail,(low 66 (by decide)).trans (get _ 1 (by simp [fixedHeader])),(low 67 (by decide)).trans (get _ 0 (by simp [fixedHeader])),?_⟩
    intro a;change queueRead d.cells 4 a=(if 0 ≤ a then (([]:List (QueueSlot w))[a-0]?).getD default else default)
    simp [queueRead,storeZero _ _ (by decide : 4≠0) (by decide : 4≠snapshotBank),storeZero _ _ (by decide : 5≠0) (by decide : 5≠snapshotBank),storeZero _ _ (by decide : 6≠0) (by decide : 6≠snapshotBank)];rfl
  · refine ⟨y,?_,blocked,liveMark,fun i=>(unchanged 0 i (by decide)).trans (bank i),?_⟩
    · simpa [liveScript,phaseStarts,prefixSize,textAt,s] using source
    · change (virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v d.cpu.coinPos).seen 0=y.coinPos;rw [pos'];exact count
  · left
    refine ⟨(mem _).trans ready,rfl,0,?_,by change 2 ≤ 2;decide,(mem _).trans bg2,?_⟩
    · refine ⟨?_,fun i=>storeZero 1 i (by decide) (by decide),?_⟩
      · intro j hj;exact (mem _).trans (bgMarks j hj)
      · change (virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v d.cpu.coinPos).seen 1=0;rw [pos'];exact background
    · intro a ha;change a < 2 at ha;interval_cases a
      · exact ((mem _).trans bgTag).trans (get 80 k (by simp [fixedHeader]))
      · have val:= (mem _).trans bgPos
        change d.cpu.mem 105=BitVec.ofNat w (prefixSize k σ 0);rw [baseSize];exact val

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

private theorem bootToRead (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ ≤ w)
    (fin:(∀ j ≤ (snapshotScript k []).length,opTime R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) j≠⊤) ∨ ∃ d,bankComplete (program R cap slice) ω (bankInit w [k])=some d) :
    ∃ d,bankComplete (program R cap slice) ω (bankInit w [k])=some d ∧ LaneBoundary R cap slice k σ last 0 v d ∧ InitialLane R cap slice k σ last v d :=by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let root:=bankInit w [k];let s:=2^k
  let a:=(block R cap slice loc .start).length;let z:=bankRun L ω root a
  obtain ⟨widthW,kW,wider,sW⟩:=machineWidths k σ w width
  obtain ⟨hp,he,_,hpos,file,marks,words,initialPath⟩:=native_fifo_bootstrap linked R cap slice w k widthW kW sW ω
  have atZ:z.cpu.pc=loc .runLive:=hp
  have zeroCells:z.cells=0:=(initialPath a le_rfl).1
  obtain ⟨header,isBoot,zeroCursor⟩:=headerFromValues R k cap slice z file
  have inside:∃ t,(hostTick L (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨0,z⟩:=⟨a,hostUntil L ω _ last 0 root a (fun j hj=>(initialPath j hj.le).2)⟩
  have eligible:(∀ j ≤ (snapshotScript k []).length,opTime R (laneWords 0 v) [k,s] ((snapshotScript k []).map Op.words) j≠⊤) ∨ forwardRead L ω z:=by
    rcases fin with allowed|⟨d,h⟩
    · exact Or.inl allowed
    · obtain ⟨n,nd,finished,_⟩:=(firstComplete L ω root d).1 h
      exact Or.inr (inheritRead L ω root a (initialPath a le_rfl).2 ⟨n,nd▸finished⟩)
  obtain ⟨b,y,ep,empty,clear,frame,script,blocked,livePC,liveMem,fr,coins,unused,never⟩:=driveBoot linked scan oneStep jobs R cap slice k σ last ω v paired z inside wider hp he (header 41 0 (by simp [fixedHeader])) (header 4 1 (by simp [fixedHeader])) (header 5 0 (by simp [fixedHeader])) (header 84 2 (by simp [fixedHeader])) (header 85 3 (by simp [fixedHeader])) isBoot zeroCursor (header 34 s (by simp [fixedHeader,s])) marks words (fun i=>by rw [zeroCells];rfl) hpos eligible
  let u:=bankRun L ω z b
  have hu:Header k u:=fun r n row=>(frame r (fixedHeaderFile R k r n row)).trans (header r n row)
  have emptyBank (j : ℕ) (hj:j≠0) (i : ℕ):u.cells (j,i)=0:=by have f:=fr j hj i;change u.cells (j,i)=z.cells (j,i) at f;rw [zeroCells] at f;exact f
  obtain ⟨r,closed,prior,properties⟩:=initialLaunch linked R cap slice k σ last ω v u y wider ep empty clear hu script blocked livePC liveMem emptyBank coins unused
  let endState:=bankRun L ω u r
  have half:bankRun L ω root (a+b)=u:=runAdd L ω root a b
  have whole:bankRun L ω root ((a+b)+r)=endState:=by rw [runAdd,half]
  have early:∀ j<(a+b)+r,¬BankCompleted L (bankRun L ω root j):=by
    intro j hj;by_cases before:j ≤ a+b
    · have working:¬BankCompleted L u:=never b le_rfl
      exact noEarly L ω root (a+b) (half▸working) j before
    · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le (by omega:a+b ≤ j)
      rw [hn,runAdd,half];exact prior n (by omega)
  exact ⟨endState,(firstComplete L ω root endState).2 ⟨(a+b)+r,whole.symm,closed,early⟩,properties⟩

open SnapshotArenas

private theorem fixedInitial {w : ℕ} (k cap slice : ℕ) (c : BankConfig w)
    (boot:c.cpu.mem Reg.booting=0) (constants:∀r n,(r,n)∈initialFixed k cap slice w → c.cpu.mem r=BitVec.ofNat w n) :
    ∀r n,(r,n)∈phaseFixed k cap slice w → c.cpu.mem r=BitVec.ofNat w n:=by
  intro r n row
  simp [phaseFixed] at row
  rcases row with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,rfl⟩ <;>first | exact boot | exact constants _ _ (by simp [initialFixed])
private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

theorem solution (cst : ℝ) (e : ℕ) (K : ℝ) (hc:1<cst) (hK:0<K) (frozen : FrozenSnapshotSpec)
    (linked : LinkedProgramSpec) (scan : OracleScanSpec) (core : StreamingJobStepSpec) (R : Program) (cap slice k : ℕ) (hk:1≤k) (σ : List Op) (last w : ℕ)
    (ω v : ℕ→BitVec w) (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:12*widthReq k σ ≤ w)
    (d : BankConfig w) (returned:bankComplete (program R cap slice) ω (bankInit w [k])=some d) :
    PhysicalBoundary cst e K R cap slice k σ last 0 ω v d :=by
  let L:=program R cap slice;let s:=2^k;let f:FrozenTask:=⟨[],[]⟩
  have slim:2 ≤ s:=Nat.pow_le_pow_right (by decide : 0<2) hk
  have base:prefixSize k σ 0=s:=by simp [prefixSize,textAt,s]
  have sf:s ≤ maxLen k σ:=((max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)).1
  have width0:8*widthReq k σ ≤ w:=by omega
  have jobs:StreamingJobRunSpec:=(bank_streaming_source_job (banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1)).2
  obtain ⟨c,ret,weak,initLane⟩:=bootToRead linked scan core jobs R cap slice k σ last ω v paired width0 (Or.inr ⟨d,returned⟩)
  have same:c=d:=Option.some.inj (ret.symm.trans returned);subst c
  obtain ⟨seed,imm,clear,confined,high,other,ret0,marks,words,notBoot,work0,init0,quota,swp,len,cur,lim,head,tail,raw,tag,pos,letter,pending⟩:=
    native_fifo_initial_snapshot_and_retirement linked scan core R cap slice k σ last w ω v paired width0 d returned
  have ptr:Pointers (physical w false) d.cpu.mem:=by exact ⟨words _ _ (by simp [initialFixed,physical]),words _ _ (by simp [initialFixed,physical]),words _ _ (by simp [initialFixed,physical]),words _ _ (by simp [initialFixed,physical]),words _ _ (by simp [initialFixed,physical])⟩
  obtain ⟨h,_,hs,_,launch,atZero⟩:=native_fifo_starts_snapshot_history frozen R k w σ width false s s f slim (by omega) (by change 0 ≤ s;omega)
    (by change 0 ≤ _;omega) sf sf d seed imm clear confined ptr quota work0 marks
  have first:0<History.first s:=by unfold History.first phaseLength;omega
  have rWord:d.cpu.mem Reg.retired=BitVec.ofNat w 2:=words _ _ (by simp [initialFixed])
  have fits:2*(2^k)+8 < 2^(w-1):=(machineWidths k σ w width0).2.2.1
  have ww:2<2^w:=by have lo:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide : 0<2) (by omega);omega
  have m0:retiredCells L ω k σ 0=0:=by
    unfold retiredCells;simp only [List.take_zero];rw [show bankComplete L ω (bankInit w [k])=some d from returned]
    change (bankKeys d (d.cpu.mem Reg.retired).toNat).card=0;rw [rWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ww];exact ret0
  have retiring:retiringScale k σ 0=s:=by change prefixSize k σ 0=s;exact base
  have sign:0 ≤ Real.logb 2 (s:ℝ):=Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ s by omega))
  unfold PhysicalBoundary
  dsimp only [onlineReplay,List.take_zero,List.foldl_nil,replayInitial,ReplayController.initial]
  change LaneBoundary R cap slice k σ last 0 v d ∧ _
  refine ⟨weak,fixedInitial k cap slice d notBoot words,⟨h,hs.trans base.symm,launch,atZero⟩,?_,words _ _ (by simp [initialFixed]),lim,?_,?_,?_,?_,?_,?_⟩
  · simp only [InitializerAt,Nat.zero_mul];left;refine ⟨init0,first,True.intro,?_,?_,by change 2 ≤ 2;decide,?_⟩
    · simp
    · exact initLane
    · change 2 ≤ 3 ∧ d.cpu.mem Reg.bgPending=2 ∧ _
      refine ⟨by decide,pending,?_⟩;intro i hi
      change i<2 at hi;interval_cases i
      · exact tag
      · exact pos
  · refine ⟨0,rfl,head,tail,words _ _ (by simp [initialFixed]),words _ _ (by simp [initialFixed]),?_⟩
    intro i;change queueRead d.cells queueBank i=_
    simp only [List.map_nil,List.getElem?_nil,Option.getD_none,Nat.zero_le,if_true]
    change (⟨d.cells (4,i),d.cells (5,i),d.cells (6,i)⟩:QueueSlot w)=default
    rw [other 4 (by decide) (by decide),other 5 (by decide) (by decide),other 6 (by decide) (by decide)];rfl
  · change d.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (retiredCells L ω k σ 0) _);rw [m0];simpa [sweepQuota] using swp
  · change (bankKeys d 2).card=retiredCells L ω k σ 0-sweptSlots (retiredCells L ω k σ 0) _ 0;rw [m0,ret0];rfl
  · change retiredCells L ω k σ 0+1<_;rw [m0];omega
  · change (retiredCells L ω k σ 0:ℝ) ≤ K*(retiringScale k σ 0)*scaleWork cst e k (retiringScale k σ 0)
    rw [m0,retiring];simp only [Nat.cast_zero];unfold scaleWork;positivity
  · intro b hb a;exact other b (by omega) (by change b≠3;omega) a
