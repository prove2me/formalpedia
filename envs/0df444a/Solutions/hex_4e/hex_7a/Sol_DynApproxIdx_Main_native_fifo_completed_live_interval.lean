-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_completed_live_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:02:50.399526+00:00
-- url     : https://prove2.me/submissions/ffce68d3-1d1d-433c-a7d8-3a638b7bb8bc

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
theorem solution (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ) (bankId : Fin 3) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (c : BankConfig w) (s : Config w) (header : List ℕ)
    (reached:∃ r,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨op,c⟩)
    (wide:6 < 2^(w-1)) (pc:c.cpu.pc=address R cap slice .runLive) (fitInput:c.cpu.input.length+1<2^(w-1)) (role:c.cpu.mem Reg.live=BitVec.ofNat w bankId.val)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c (sourceMarks R bankId) R.length s.pc)
    (word:JobInput c s header) (bank:∀ a,c.cells (bankId.val,a)=s.mem a)
    (count:(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v c.cpu.coinPos).seen (liveScript k σ op).tag=s.coinPos)
    (fin:(∃ y,complete R (laneWords (liveScript k σ op).tag v) s=some y) ∨ (∃ j,BankCompleted (program R cap slice) (bankRun (program R cap slice) ω c j))) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
    ∃ t y,let d:=bankRun L ω c t;d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ complete R (laneWords (liveScript k σ op).tag v) s=some y ∧ IsCompleted R y ∧
      d.cpu.output=c.cpu.output++y.output.drop s.output.length ∧ SourcePCMarks d (sourceMarks R bankId) R.length y.pc ∧
      (∀ a,d.cells (bankId.val,a)=y.mem a) ∧ (∀ b≠bankId.val,∀ a,d.cells (b,a)=c.cells (b,a)) ∧ (∀ i,2 ≤ i → (i<16 ∨ 22 ≤ i) → i≠24 → (i<sourceMarks R bankId ∨ sourceMarks R bankId+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      seen d.cpu.coinPos (liveScript k σ op).tag=y.coinPos ∧ (∀ b≠(liveScript k σ op).tag,seen d.cpu.coinPos b=seen c.cpu.coinPos b) ∧ (∀ u ≤ t,¬BankCompleted L (bankRun L ω c u)) ∧ d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) ∧ (∃ h,(hostTick L (σ.map Op.words) last ω)^[h] (initialCursor w k)=⟨op,d⟩) ∧ ∃ n : ℕ,y=run R (laneWords (liveScript k σ op).tag v) s n ∧ (n:ℕ∞)=time R (laneWords (liveScript k σ op).tag v) s ∧
        t≤5+(n+1)*(R.length+25) ∧ ∀j≤t,∃ i≤n,((bankRun L ω c j).cells.support.card:ℕ∞)≤
          (otherBankCells c bankId.val:ℕ∞)+usedCells (run R (laneWords (liveScript k σ op).tag v) s i)+5 := by
  classical
  let L:=program R cap slice;let loc:=address R cap slice;let η:=laneWords (liveScript k σ op).tag v
  let tick:=hostTick L (σ.map Op.words) last ω;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
  have labels:∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?:=(linked R cap slice).2
  obtain ⟨a,_,atime,hp,input,out,pos,cells,regs⟩:=selectLive L loc bankId (labels .runLive) ω c pc role one wide
  let x:=bankRun L ω c a
  have xpc:x.cpu.pc=loc (.liveImage bankId):=hp
  have nblock:¬BankCompleted L x:=by rintro ⟨⟨j,h⟩,_⟩;rw [xpc] at h;exact imageOpen R cap slice bankId loc L (labels (.liveImage bankId)) j h
  have here:∃ t,tick^[t] init=⟨op,x⟩:=by obtain ⟨r,h⟩:=reached;refine ⟨a+r,?_⟩;rw [Function.iterate_add_apply,h];exact hostUntil L ω _ last op c a (fun j hj=>noEarly L ω c a nblock j hj.le)
  have high:128 ≤ sourceMarks R bankId:=by simp [sourceMarks]
  have mx:SourcePCMarks x (sourceMarks R bankId) R.length s.pc:=fun i hi=>(regs _ (by have := high;change sourceMarks R bankId+i≠24;omega)).trans (marks i hi)
  have cx:∀ i,x.cells (bankId.val,i)=s.mem i:=by intro i;change (bankRun L ω c a).cells (bankId.val,i)=_;rw [cells];exact bank i
  have oneX:x.cpu.mem 4=1:=(regs _ (by decide)).trans one;have zeroX:x.cpu.mem 5=0:=(regs _ (by decide)).trans zero
  have raw:x.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c a).cpu.input.length + 1 < _;rw [input];exact fitInput
  have stage:JobInput x s header:=by
    obtain ⟨len,head,tail,fields,meaning⟩:=word
    refine ⟨len,(regs _ (by decide)).trans head,?_,fun i hi=>(regs _ (by change 16+i≠24;omega)).trans (fields i hi),?_⟩
    · change (bankRun L ω c a).cpu.mem 20=_;rw [regs 20 (by decide),tail];change BitVec.ofNat w c.cpu.input.length=BitVec.ofNat w (bankRun L ω c a).cpu.input.length;rw [input]
    · rw [meaning];change header++c.cpu.input=header++(bankRun L ω c a).cpu.input;rw [input]
  have cnt:seen x.cpu.coinPos (liveScript k σ op).tag=s.coinPos:=by change seen (bankRun L ω c a).cpu.coinPos (liveScript k σ op).tag=_;rw [pos];exact count
  have tracked:=((native_fifo_matched_job_coins linked scan oneStep R cap slice k σ last op 0 bankId w ω v paired x s header here (by omega) raw xpc oneX zeroX mx stage cx cnt).2 (by decide))
  have draws (i j : ℕ) (hc:R[(run R η s i).pc]?=some (.coin j)) :ω (x.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos:=tracked.1 i j hc
  have behavior:=native_fifo_source_job_progress linked oneStep jobs R cap slice bankId true w ω η x s header (by omega) raw xpc oneX zeroX mx stage cx draws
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
  · intro j lo normal scratch outside;exact (fregs j lo normal outside).trans (regs j scratch)
  · change seen d.cpu.coinPos (liveScript k σ op).tag=y.coinPos;rw [←same];exact trackedCount
  · intro b hb;change seen d.cpu.coinPos b=seen c.cpu.coinPos b;rw [←same];have f:=others b hb;change seen e.cpu.coinPos b=seen (bankRun L ω c a).cpu.coinPos b at f;rw [pos] at f;exact f
  · have epos:d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos):=by
      change d.cpu.coinPos=x.cpu.coinPos+(y.coinPos-s.coinPos) at cpos;rw [cpos];change x.cpu.coinPos=c.cpu.coinPos at pos;rw [pos]
    have reachD:∃ h,tick^[h] init=⟨op,d⟩:=by
      obtain ⟨r,rr⟩:=reached
      refine ⟨a+u+r,?_⟩;rw [Function.iterate_add_apply,rr,hostUntil L ω (σ.map Op.words) last op c (a+u) (fun j hj=>noEarly L ω c (a+u) (both ▸ dopen) j hj.le),both]
    refine ⟨noEarly L ω c (a+u) (both▸dopen),epos,reachD,n,rfl,firstTicks R η s n completeY early,by omega,?_⟩
    intro j hj
    by_cases inSel:j≤a
    · refine ⟨0,Nat.zero_le _,?_⟩
      have g:=growRun L ω c j
      have gz : ((bankRun L ω c j).cells.support.card:ℕ∞)≤(c.cells.support.card:ℕ∞)+5 := by exact_mod_cast (show (bankRun L ω c j).cells.support.card≤c.cells.support.card+5 by omega)
      rw [currentSpace bankId.val c c s bank (fun _ _ _=>rfl)] at gz;exact gz
    · have shift:j=a+(j-a):=by omega
      obtain ⟨i,hi,hs⟩:=(peak (j-a) (by omega)).2
      have oth:otherBankCells x bankId.val=otherBankCells c bankId.val:=by unfold otherBankCells;change x.cells=c.cells at cells;rw [cells]
      change ((bankRun L ω x (j-a)).cells.support.card:ℕ∞)≤(otherBankCells x bankId.val:ℕ∞)+usedCells (run R η s i)+1 at hs
      rw [oth] at hs
      refine ⟨i,hi,?_⟩;rw [shift,runAdd];exact hs.trans (add_le_add (le_refl _) (by decide : (1:ℕ∞)≤5))

