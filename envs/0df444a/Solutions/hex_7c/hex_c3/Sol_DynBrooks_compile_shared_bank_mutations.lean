-- Prove2me | solution 1 for DynBrooks.compile_shared_bank_mutations
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:19:55.359874+00:00
-- url     : https://prove2.me/submissions/358dde4c-b9f9-4a26-af0c-a2c06a291354

import Definitions.hex_18.hex_88.Def_DynBrooks_SharedWriteKernel

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem keyWrites (key : BankKey) : Writes {0,6} (packedReadKey key) := by
  cases key with
  | lit n => exact literalWrites _ _
  | reg i =>
    apply writesCons rfl (by simp)
    exact writesZero

private theorem keyResult {w R start : ℕ} {valid : PackedMemPred} (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) (key : BankKey) (hpc : s.pc=start) (v : PackedRegData R valid b s)
    (hkey : match key with | .lit n => n<2^w | .reg i => i<R) (link : PackedCodeAt P start (packedReadKey key)) :
    ((run P ω s (packedReadKey key).length).mem 6).toNat=key.eval b.cpu := by
  cases key with
  | lit n =>
    have h := literalWord P ω 6 n (by decide) s link hpc
    change ((run P ω s (packedLiteral 6 n).length).mem 6).toNat=n
    rw [h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hkey]
  | reg i =>
    have hi : P[s.pc]?=some (.bor 6 (packedCoreReg i) (packedCoreReg i)) := by
      rw [hpc]; simpa [packedReadKey] using link 0 (by simp [packedReadKey])
    change ((step P ω s).mem 6).toNat=(b.cpu.mem i).toNat
    simp [step,hi,Config.assign,v.regs i hkey]

private def A (R B : ℕ) : ℝ := ((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)
private def factor {R B : ℕ} (K : SharedWriteKernel R B) (span : ℕ) : ℝ := span+K.C+A R B

private theorem Apos (R B : ℕ) : 0≤A R B := by unfold A; positivity

private theorem leReal_mono {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (le : a≤b) : LeReal x b := by
  obtain ⟨i,hi,hl⟩ := h
  exact ⟨i,hi,hl.trans le⟩

private theorem pointSpace {w R B} (storage : SharedBankStorageSpec) (b : BankConfig w) (s : Config w)
    (inv : sharedBankInvariant R B w b.cells s.mem) : LeReal (usedCells s) (A R B*(1+b.cells.support.card)) := by
  obtain ⟨v⟩ := inv
  exact (storage.2.2 R B w b s v).2.1

private structure Prepared {w} (R B : ℕ) (P : Program) (ω : ℕ → BitVec w) (b : BankConfig w)
    (s : Config w) (t : ℕ) : Prop where
  data : PackedRegData R (sharedBankInvariant R B) b (run P ω s t)
  safe : ∀ i<t, ¬IsCompleted P (run P ω s i)
  space : ∀ i≤t, LeReal (usedCells (run P ω s i)) (A R B*(1+b.cells.support.card))

private def temps : Finset ℕ := {0,2,4,6,10}

private theorem tempWorking {R a : ℕ} (h : a∈temps) : packedWorkingReg R a := by
  simp only [temps,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact Or.inl ⟨by decide,by decide⟩

private theorem coreOutside (i : ℕ) : packedCoreReg i∉temps := by
  simp only [temps,Finset.mem_insert,Finset.mem_singleton,packedCoreReg]
  omega

private theorem frameView {w R B} (storage : SharedBankStorageSpec) (b : BankConfig w) (s d : Config w)
    (v : PackedRegData R (sharedBankInvariant R B) b s) (frame : ∀ a∉temps,d.mem a=s.mem a)
    (inp : d.input=s.input) (out : d.output=s.output) (coin : d.coinPos=s.coinPos) :
    PackedRegData R (sharedBankInvariant R B) b d := by
  refine ⟨fun i hi => (frame _ (coreOutside i)).trans (v.regs _ hi),?_,
    inp.trans v.input,out.trans v.output,coin.trans v.coins⟩
  exact storage.2.1 R B w _ _ _ v.cells fun a ha => frame a (fun h => ha (tempWorking h))

private theorem putPrepare {w R B} (storage : SharedBankStorageSpec) (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) (key : BankKey) (src : ℕ)
    (v : PackedRegData R (sharedBankInvariant R B) b s) (rs : src<R)
    (ks : match key with | .lit n => n<2^w | .reg i => i<R)
    (link : PackedCodeAt P s.pc (sharedPutPrefix key src)) :
    let t := (sharedPutPrefix key src).length
    Prepared R B P ω b s t ∧ (run P ω s t).pc=s.pc+t ∧
    ((run P ω s t).mem 6).toNat=key.eval b.cpu ∧ (run P ω s t).mem 10=b.cpu.mem src := by
  let X := sharedPutPrefix key src
  have writes : Writes temps X := by
    apply writesAdd (writesLarger (keyWrites key) (by intro a ha; simp only [temps,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto))
    apply writesCons rfl (by simp [temps]); exact writesZero
  have info := straight ω s link rfl writes X.length le_rfl
  have view (i : ℕ) (hi : i≤X.length) : PackedRegData R (sharedBankInvariant R B) b (run P ω s i) := by
    obtain ⟨_,f,inpc,out,coin⟩ := straight ω s link rfl writes i hi
    exact frameView storage b s _ v f inpc out coin
  refine ⟨⟨view _ le_rfl,simpleReadNever ω s link rfl writes,fun i hi => pointSpace storage b _ (view i hi).cells⟩,
    info.1,?_⟩
  let K := packedReadKey key
  let x := run P ω s K.length
  have kcode : PackedCodeAt P s.pc K := leftCode link
  have fx := straight ω s kcode rfl (keyWrites key) K.length le_rfl
  have value : x.mem (packedCoreReg src)=b.cpu.mem src := by
    rw [fx.2.1 _ (by simp [packedCoreReg]; omega),v.regs _ rs]
  have atCopy : P[x.pc]?=some (.bor 10 (packedCoreReg src) (packedCoreReg src)) := by
    rw [fx.1]; simpa [K] using rightCode link 0 (by simp)
  have kt := keyResult P ω b s key rfl v ks kcode
  have len : X.length=K.length+1 := by simp [X,K,sharedPutPrefix]
  change ((run P ω s X.length).mem 6).toNat=_ ∧ (run P ω s X.length).mem 10=_
  rw [len,next]
  change ((step P ω x).mem 6).toNat=_ ∧ (step P ω x).mem 10=_
  simp only [step,atCopy,value,BitVec.or_self,Config.assign,Function.update_self]
  simpa using kt

private structure Quiet {w} (s d : Config w) : Prop where
  mem : ∀ a∉temps,d.mem a=s.mem a
  input : d.input=s.input
  output : d.output=s.output
  coins : d.coinPos=s.coinPos

private theorem Quiet.self {w} (s : Config w) : Quiet s s := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

private theorem Quiet.assign {w} {s d : Config w} (q : Quiet s d) (a : ℕ) (ha : a∈temps) (x : BitVec w) :
    Quiet s (d.assign a x) := by
  refine ⟨?_,q.input,q.output,q.coins⟩
  intro i hi
  simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact hi ha : i≠a)] using q.mem i hi

private theorem Quiet.jump {w} {s d : Config w} (q : Quiet s d) (pc : ℕ) : Quiet s {d with pc:=pc} :=
  ⟨q.mem,q.input,q.output,q.coins⟩

private theorem popTrace {w R B} (storage : SharedBankStorageSpec) (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) (v : PackedRegData R (sharedBankInvariant R B) b s)
    (bank done t : ℕ) (link : PackedCodeAt P s.pc (sharedPopPrefix R B bank done)) (bound : t ≤ 6)
    (atPC : ∀ j < t,(run P ω s j).pc=s.pc+j) (quiet : ∀ j ≤ t,Quiet s (run P ω s j)) : Prepared R B P ω b s t := by
  have data (j : ℕ) (hj : j ≤ t) : PackedRegData R (sharedBankInvariant R B) b (run P ω s j) :=
    let q := quiet j hj
    frameView storage b s _ v q.mem q.input q.output q.coins
  refine ⟨data t le_rfl,?_,fun i hi => pointSpace storage b _ (data i hi).cells⟩
  intro i hi hc
  obtain ⟨⟨a,ha⟩,_⟩ := hc
  have hl : i<(sharedPopPrefix R B bank done).length := by change i < 6; omega
  rw [atPC i hi,link i hl] at ha
  have hm := List.mem_of_getElem? ha
  simp [sharedPopPrefix] at hm

private theorem previousSign {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (small : n < 2^(w-1)) :
    (BitVec.ofNat w n - 1).msb=false := by
  have full : n < 2^w := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have sub : BitVec.ofNat w n-1=BitVec.ofNat w (n-1) := BitVec.ofNat_sub_ofNat_of_le _ 1 (by omega) (by omega)
  rw [sub,BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp; omega

open Classical in
private theorem popPrepare {w R B} (storage : SharedBankStorageSpec) (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) (bank done : ℕ) (hb : bank < B) (hw : 0 < w)
    (v : PackedRegData R (sharedBankInvariant R B) b s) (link : PackedCodeAt P s.pc (sharedPopPrefix R B bank done)) :
    if h : (bankKeys b bank).Nonempty then
      Prepared R B P ω b s 6 ∧ (run P ω s 6).pc=s.pc+6 ∧
        ((run P ω s 6).mem 6).toNat=(bankKeys b bank).min' h ∧ (run P ω s 6).mem 10=0
    else Prepared R B P ω b s 3 ∧ (run P ω s 3).pc=done := by
  classical
  obtain ⟨S⟩ := v.cells
  let keys := bankKeys b bank
  let cnt := packedCountReg R bank
  have cntHigh : 32 ≤ cnt := by dsimp [cnt,packedCountReg,packedCoreReg]; omega
  have cval : s.mem cnt=BitVec.ofNat w keys.card := S.counts bank hb
  have op0 : P[s.pc]?=some (.one 0) := by simpa [sharedPopPrefix] using link 0 (by simp [sharedPopPrefix])
  have op1 : P[s.pc+1]?=some (.sub 2 cnt 0) := by simpa [cnt,sharedPopPrefix] using link 1 (by simp [sharedPopPrefix])
  have op2 : P[s.pc+2]?=some (.bltz 2 done) := by simpa [sharedPopPrefix] using link 2 (by simp [sharedPopPrefix])
  have op3 : P[s.pc+3]?=some (.sub 10 0 0) := by simpa [sharedPopPrefix] using link 3 (by simp [sharedPopPrefix])
  have op4 : P[s.pc+4]?=some (.sub 4 10 0) := by simpa [sharedPopPrefix] using link 4 (by simp [sharedPopPrefix])
  have op5 : P[s.pc+5]?=some (.bxor 6 (sharedRootAddr R B bank) 4) := by simpa [sharedPopPrefix] using link 5 (by simp [sharedPopPrefix])
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 (BitVec.ofNat w keys.card-1)
  have p1 : s1.pc=s.pc+1 := rfl
  have p2 : s2.pc=s.pc+2 := rfl
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp [step,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have a : s1.mem cnt=s.mem cnt := by simp [s1,Config.assign,show cnt≠0 by omega]
    have u : s1.mem 0=1 := by simp [s1,Config.assign]
    simp [step,p1,op1,a,u,cval,s2]
  have q1 : Quiet s s1 := (Quiet.self s).assign 0 (by simp [temps]) 1
  have q2 : Quiet s s2 := q1.assign 2 (by simp [temps]) _
  have allOnes : (~~~(0 : BitVec w))=BitVec.allOnes w := BitVec.not_zero
  have unmask (x : BitVec w) : (~~~x ^^^ ~~~(0:BitVec w))=x := by rw [allOnes,BitVec.xor_allOnes,BitVec.not_not]
  have minusOne : (0 : BitVec w)-1= ~~~(0 : BitVec w) :=
    ((BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes).trans BitVec.not_zero.symm
  have cond : s2.mem 2=BitVec.ofNat w keys.card-1 := by simp [s2,Config.assign]
  by_cases occupied : keys.Nonempty
  · rw [dif_pos occupied]
    let key := keys.min' occupied
    have knz := Finset.card_pos.mpr occupied
    have kcard : keys.card ≤ b.cells.support.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have fit := S.capacity
    unfold bankFits at fit
    have small : keys.card < 2^(w-1) := by nlinarith only [kcard,fit]
    have sign := previousSign hw knz small
    let s3 := {s2 with pc:=s.pc+3}
    let s4 := s3.assign 10 0
    let s5 := s4.assign 4 (~~~0)
    let s6 := s5.assign 6 (BitVec.ofNat w key)
    have p3 : s3.pc=s.pc+3 := rfl
    have p4 : s4.pc=s.pc+4 := rfl
    have p5 : s5.pc=s.pc+5 := rfl
    have p6 : s6.pc=s.pc+6 := rfl
    have r3 : run P ω s 3=s3 := by rw [next s 2,r2]; simp only [step,p2,op2,cond,sign,Bool.false_eq_true,if_false]; rfl
    have r4 : run P ω s 4=s4 := by rw [next s 3,r3]; simp [step,p3,op3,s4]
    have r5 : run P ω s 5=s5 := by
      rw [next s 4,r4]
      have one : s4.mem 0=1 := by simp [s4,s3,s2,s1,Config.assign]
      have zero : s4.mem 10=0 := by simp [s4,Config.assign]
      simp only [step,p4,op4,zero,one,minusOne]
      rfl
    have r6 : run P ω s 6=s6 := by
      rw [next s 5,r5]
      have top : s.mem (sharedRootAddr R B bank)= ~~~BitVec.ofNat w key := by
        have h := (storage.2.2 R B w b s S).2.2.2 bank hb
        have atRoot := h.2.2.2.2.2.2.2.2.2 occupied
        have eq : packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B bank)+
            2*sharedBankStride B=sharedRootAddr R B bank := by unfold sharedRootAddr packedPageField; ring
        rwa [eq] at atRoot
      have rootHigh : 32 ≤ sharedRootAddr R B bank := by unfold sharedRootAddr packedPageField sharedBankBase; omega
      have keep : s5.mem (sharedRootAddr R B bank)=s.mem (sharedRootAddr R B bank) := by
        simp [s5,s4,s3,s2,s1,Config.assign,show sharedRootAddr R B bank≠0 by omega,
          show sharedRootAddr R B bank≠2 by omega,show sharedRootAddr R B bank≠4 by omega,show sharedRootAddr R B bank≠10 by omega]
      have mask : s5.mem 4= ~~~0 := by simp [s5,Config.assign]
      simp only [step,p5,op5,keep,top,mask,unmask]
      rfl
    have q3 : Quiet s s3 := q2.jump _
    have q4 : Quiet s s4 := q3.assign 10 (by simp [temps]) _
    have q5 : Quiet s s5 := q4.assign 4 (by simp [temps]) _
    have q6 : Quiet s s6 := q5.assign 6 (by simp [temps]) _
    have ready : Prepared R B P ω b s 6 := by
      apply popTrace storage P ω b s v bank done 6 link le_rfl
      · intro i hi; interval_cases i
        · rfl
        · rw [r1]; exact p1
        · rw [r2]; exact p2
        · rw [r3]
        · rw [r4]; exact p4
        · rw [r5]; exact p5
      · intro i hi; interval_cases i
        · exact Quiet.self s
        · rw [r1]; exact q1
        · rw [r2]; exact q2
        · rw [r3]; exact q3
        · rw [r4]; exact q4
        · rw [r5]; exact q5
        · rw [r6]; exact q6
    have hmin : key∈keys := Finset.min'_mem _ _
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hmin
    have limit : key < 2^w := ha' ▸ (S.keysFit a (Finset.mem_filter.mp ha).1).2
    refine ⟨ready,?_,?_,?_⟩
    · rw [r6]; exact p6
    · rw [r6]; change (s6.mem 6).toNat=key; simp [s6,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit]
    · rw [r6]; simp [s6,s5,s4,Config.assign]
  · rw [dif_neg occupied]
    have empty : keys=∅ := Finset.not_nonempty_iff_eq_empty.mp occupied
    have sign : (BitVec.ofNat w keys.card-1).msb=true := by
      rw [empty,Finset.card_empty]
      change ((0 : BitVec w)-1).msb=true
      rw [minusOne,allOnes,BitVec.msb_allOnes hw]
    let s3 := {s2 with pc:=done}
    have r3 : run P ω s 3=s3 := by rw [next s 2,r2]; simp only [step,p2,op2,cond,sign,if_true]; rfl
    have q3 : Quiet s s3 := q2.jump _
    refine ⟨?_,by rw [r3]⟩
    apply popTrace storage P ω b s v bank done 3 link (by decide)
    · intro i hi; interval_cases i
      · rfl
      · rw [r1]; exact p1
      · rw [r2]; exact p2
    · intro i hi; interval_cases i
      · exact Quiet.self s
      · rw [r1]; exact q1
      · rw [r2]; exact q2
      · rw [r3]; exact q3

private def nextBank {w} (b : BankConfig w) (cells : (ℕ × ℕ) →₀ BitVec w) : BankConfig w :=
  ⟨{b.cpu with pc:=b.cpu.pc+1},cells⟩

private def post {w R B} (K : SharedWriteKernel R B) (span done : ℕ) (P : Program)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (cells : (ℕ × ℕ) →₀ BitVec w) : Prop :=
  let z := b.cells.support.card
  let z' := cells.support.card
  let cap := bankFits (sharedBankGuard R B) w z ∧ bankFits (sharedBankGuard R B) w z'
  ((∀ n, ¬IsCompleted P (run P ω s n)) ∧ ¬cap) ∨ ∃ t : ℕ, 0 < t ∧
    (run P ω s t).pc=done ∧ PackedRegData R (sharedBankInvariant R B) (nextBank b cells) (run P ω s t) ∧
    (∀ u < t, ¬IsCompleted P (run P ω s u)) ∧
    (cap → (t : ℝ) ≤ factor K span*((Nat.clog 2 (max z z'+2) : ℝ)+1)^2 ∧
      ∀ u ≤ t, LeReal (usedCells (run P ω s u)) (factor K span*(1+max z z')))

private theorem squareOne (h : ℕ) : (1 : ℝ)≤((h:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) h,sq_nonneg (h:ℝ)]

private theorem factorLaws {R B} (K : SharedWriteKernel R B) (span : ℕ) :
    (span : ℝ)+K.C ≤ factor K span ∧ K.C ≤ factor K span ∧ A R B ≤ factor K span := by
  have ha := Apos R B
  have hc := K.positive
  have hs := Nat.cast_nonneg (α:=ℝ) span
  unfold factor
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem prefixSpace {R B} (K : SharedWriteKernel R B) (span z z' : ℕ) {x : ℕ∞}
    (h : LeReal x (A R B*(1+z))) : LeReal x (factor K span*(1+max z z')) := by
  apply leReal_mono h
  exact mul_le_mul ((factorLaws K span).2.2)
    (by norm_cast; omega) (by positivity) ((Apos R B).trans (factorLaws K span).2.2)

private theorem continueWrite {w R B} (K : SharedWriteKernel R B) (span done : ℕ) (P : Program)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (bank t : ℕ) (hb : bank < B) (hw : K.w₀ ≤ w)
    (tshort : t ≤ span) (prep : Prepared R B P ω b s t) (pc : (run P ω s t).pc=s.pc+t)
    (link : PackedCodeAt P (s.pc+t) (K.code bank (s.pc+t) done)) :
    post K span done P ω b s (b.cells.update (bank,((run P ω s t).mem 6).toNat) ((run P ω s t).mem 10)) := by
  let d := run P ω s t
  let cells := b.cells.update (bank,(d.mem 6).toNat) (d.mem 10)
  let z := b.cells.support.card
  let z' := cells.support.card
  obtain ⟨st⟩ := prep.data.cells
  rcases K.execute bank hb P (s.pc+t) done w ω d b.cells hw pc st link with
      ⟨stall,bad⟩ | ⟨r,rpos,finished,st',regs,inp,out,coin,noblock,cost⟩
  · refine Or.inl ⟨?_,bad⟩
    intro n hn
    by_cases earlier : n < t
    · exact prep.safe n earlier hn
    · have eq : run P ω s n=run P ω d (n-t) := by
        simpa [show t+(n-t)=n by omega,d] using forward (P:=P) (ω:=ω) s t (n-t)
      exact stall _ (eq ▸ hn)
  · refine Or.inr ⟨t+r,by omega,?_,?_,?_,?_⟩
    · rw [forward]; exact finished
    · rw [forward]
      exact ⟨fun i hi => (regs i hi).trans (prep.data.regs _ hi),st',inp.trans prep.data.input,
        out.trans prep.data.output,coin.trans prep.data.coins⟩
    · intro u hu
      by_cases earlier : u < t
      · exact prep.safe _ earlier
      · have eq : run P ω s u=run P ω d (u-t) := by
          simpa [show t+(u-t)=u by omega,d] using forward (P:=P) (ω:=ω) s t (u-t)
        rw [eq]
        exact noblock _ (by omega)
    · intro cap
      obtain ⟨time,space⟩ := cost cap
      refine ⟨?_,?_⟩
      · let q : ℝ := ((Nat.clog 2 (max z z'+2):ℝ)+1)^2
        have qone : 1 ≤ q := squareOne _
        have time' : (r:ℝ) ≤ K.C*q := time
        have tBound : (t:ℝ) ≤ span := by exact_mod_cast tshort
        have prepCost := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) span) qone
        change ((t+r : ℕ):ℝ)≤factor K span*q
        push_cast
        calc
          _ ≤ (span:ℝ)*q+K.C*q := add_le_add (tBound.trans prepCost) time'
          _ = ((span:ℝ)+K.C)*q := (add_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (factorLaws K span).1 (by linarith)
      · intro u hu
        by_cases earlier : u ≤ t
        · exact prefixSpace K span z z' (prep.space _ earlier)
        · have eq : run P ω s u=run P ω d (u-t) := by
            simpa [show t+(u-t)=u by omega,d] using forward (P:=P) (ω:=ω) s t (u-t)
          rw [eq]
          apply leReal_mono (space (u-t) (by omega))
          gcongr; exact (factorLaws K span).2.1

private theorem skipEmpty {w R B} (K : SharedWriteKernel R B) (span done : ℕ) (P : Program)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (len : 3 ≤ span)
    (prep : Prepared R B P ω b s 3) (pc : (run P ω s 3).pc=done) :
    post K span done P ω b s b.cells := by
  refine Or.inr ⟨3,by decide,pc,⟨prep.data.regs,prep.data.cells,prep.data.input,prep.data.output,prep.data.coins⟩,prep.safe,?_⟩
  intro _
  refine ⟨?_,?_⟩
  · have hs : (3:ℝ) ≤ span := by exact_mod_cast len
    have hc := K.positive
    have strong := (factorLaws K span).1
    have f : (span:ℝ)≤factor K span := by linarith
    exact (hs.trans f).trans (le_mul_of_one_le_right (by linarith) (squareOne _))
  · intro j hj
    exact prefixSpace K span _ _ (prep.space j hj)

private def maximum (L : BankProgram) (f : BankInstr → ℕ) : ℕ := (L.map f).foldr max 0

private theorem covers {L : BankProgram} (f : BankInstr → ℕ) {op : BankInstr} (h : op∈L) :
    f op ≤ maximum L f := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    change f op ≤ max (f x) (maximum L f)
    rcases List.mem_cons.mp h with rfl|hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)

private def keyBound : BankKey → ℕ
  | .lit _ => 0
  | .reg i => i+1

private def keyFits (R w : ℕ) : BankKey → Prop
  | .lit a => a < 2^w
  | .reg i => i < R

private def lit : BankKey → ℕ
  | .lit n => n
  | .reg _ => 0

private def registerBound : BankInstr → ℕ
  | .core op => op.linkRegBound
  | .fetch _ key i | .put _ key i => max (keyBound key) (i+1)
  | .count _ i => i+1
  | .pop _ => 0

private def bankBound : BankInstr → ℕ
  | .core _ => 0
  | .fetch b .. | .put b .. | .count b .. | .pop b => b+1

private def literalBound : BankInstr → ℕ
  | .fetch _ key _ | .put _ key _ => lit key
  | _ => 0

private def prefixSize : BankInstr → ℕ
  | .put _ key src => (sharedPutPrefix key src).length
  | .pop _ => 6
  | _ => 0

private def compileCode {R B} (K : SharedWriteKernel R B) (span pc : ℕ) (op : BankInstr) : Program :=
  let entry := span*pc
  let done := span*(pc+1)
  match op with
  | .put bank key src =>
    let pre := sharedPutPrefix key src
    pre ++ K.code bank (entry+pre.length) done
  | .pop bank => sharedPopPrefix R B bank done ++ K.code bank (entry+6) done
  | _ => []

private theorem putFront (key : BankKey) (src : ℕ) (tail : Program) :
    0 < (sharedPutPrefix key src++tail).length ∧ ∀ a, (sharedPutPrefix key src++tail)[0]?≠some (.read a) := by
  cases key <;> simp [sharedPutPrefix,packedReadKey,packedLiteral]

private theorem popFront (R B bank done : ℕ) (tail : Program) :
    0 < (sharedPopPrefix R B bank done++tail).length ∧ ∀ a,
      (sharedPopPrefix R B bank done++tail)[0]?≠some (.read a) := by
  simp [sharedPopPrefix]

private theorem readOperands {L : BankProgram} {w} {op : BankInstr} (hm : op∈L) (hlit : maximum L literalBound < 2^w) :
    packedReadOperands w (maximum L bankBound) (maximum L registerBound) op := by
  have reg := covers registerBound hm
  have bank := covers bankBound hm
  have literal := covers literalBound hm
  cases op with
  | core _ | put _ _ _ | pop _ => trivial
  | count b dst =>
    simp only [bankBound,registerBound] at bank reg
    exact ⟨by omega,by omega⟩
  | fetch b key dst =>
    simp only [bankBound,registerBound,literalBound] at bank reg literal
    refine ⟨by omega,by omega,?_⟩
    cases key with
    | lit a => exact (show a ≤ _ from literal).trans_lt hlit
    | reg i => change i < _; simp only [keyBound] at reg; omega

private theorem putCase {w R B} (storage : SharedBankStorageSpec) (K : SharedWriteKernel R B)
    (span : ℕ) (P : Program) (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w)
    (bank src : ℕ) (key : BankKey) (v : PackedRegData R (sharedBankInvariant R B) b s)
    (pc : s.pc=span*b.cpu.pc) (hb : bank < B) (hs : src < R)
    (ks : match key with | .lit a => a < 2^w | .reg i => i < R) (hw : K.w₀ ≤ w)
    (short : (sharedPutPrefix key src).length ≤ span)
    (link : PackedCodeAt P s.pc (compileCode K span b.cpu.pc (.put bank key src))) :
    post K span (span*(b.cpu.pc+1)) P ω b s (b.cells.update (bank,key.eval b.cpu) (b.cpu.mem src)) := by
  let pre := sharedPutPrefix key src
  have split : PackedCodeAt P s.pc (pre++K.code bank (s.pc+pre.length) (span*(b.cpu.pc+1))) := by
    simpa only [pc,compileCode,pre] using link
  obtain ⟨prep,pnext,k,vv⟩ := putPrepare storage P ω b s key src v hs ks (leftCode split)
  have final := continueWrite K span (span*(b.cpu.pc+1)) P ω b s bank pre.length hb hw short prep pnext (rightCode split)
  rw [k,vv] at final
  exact final

private theorem popCase {w R B} (storage : SharedBankStorageSpec) (K : SharedWriteKernel R B)
    (span : ℕ) (P : Program) (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w)
    (bank : ℕ) (v : PackedRegData R (sharedBankInvariant R B) b s) (pc : s.pc=span*b.cpu.pc)
    (hb : bank < B) (hw : 0 < w) (kw : K.w₀ ≤ w) (short : 6 ≤ span)
    (link : PackedCodeAt P s.pc (compileCode K span b.cpu.pc (.pop bank))) :
    post K span (span*(b.cpu.pc+1)) P ω b s
      (if h : (bankKeys b bank).Nonempty then b.cells.erase (bank,(bankKeys b bank).min' h) else b.cells) := by
  classical
  let done := span*(b.cpu.pc+1)
  have split : PackedCodeAt P s.pc (sharedPopPrefix R B bank done++ K.code bank (s.pc+6) done) := by
    simpa only [pc,compileCode,done] using link
  have info := popPrepare storage P ω b s bank done hb hw v (leftCode split)
  by_cases occupied : (bankKeys b bank).Nonempty
  · rw [dif_pos occupied] at info ⊢
    obtain ⟨prep,reach,key,zero⟩ := info
    have final := continueWrite K span done P ω b s bank 6 hb kw short prep reach (rightCode split)
    rw [key,zero,← Finsupp.erase_eq_update_zero] at final
    exact final
  · rw [dif_neg occupied] at info ⊢
    exact skipEmpty K span done P ω b s (by omega) info.1 info.2

theorem solution (storage : SharedBankStorageSpec) (kernels : ∀ R B, Nonempty (SharedWriteKernel R B))
    (L : BankProgram) : Nonempty (PackedBankMutators L) := by
  let R := maximum L registerBound
  let B := maximum L bankBound
  let base := sharedBankBase R B
  let E := sharedBankGuard R B
  let limit := maximum L literalBound
  let Q : BankInstr → ℕ := fun o => (packedReadBody base R o).length+1
  obtain ⟨K⟩ := kernels R B
  let w₀ := max K.w₀ (2*E+limit+6)
  let span := 2+maximum L Q+maximum L prefixSize+K.span
  have width : 2 ≤ span := by dsimp [span]; omega
  have wmin : 0 < w₀ := by dsimp [w₀]; omega
  have kw {w : ℕ} (h : w₀ ≤ w) : K.w₀ ≤ w := le_trans (le_max_left _ _) h
  have literals {w : ℕ} (h : w₀ ≤ w) : limit < 2^w := by
    have wp := Nat.lt_two_pow_self (n:=w)
    dsimp [w₀] at h; omega
  have fit {w : ℕ} (h : w₀ ≤ w) : bankFits E w 0 := by
    have wp := Nat.lt_two_pow_self (n:=w-1)
    dsimp [w₀] at h; simp only [bankFits,zero_add,mul_one]; omega
  refine ⟨{ span:=span,registers:=R,banks:=B,base:=base,E:=E,w₀:=w₀,C:=factor K span,code:=compileCode K span,
            valid:=sharedBankInvariant R B,width:=width,factor:=?_,regSpace:=?_,bound:=?_,operands:=?_,positive:=wmin,
            readSize:=?_,writeSize:=?_,writeEntry:=?_,zero:=?_,preserve:=?_,space:=?_,payload:=?_,counts:=?_,execute:=?_ }⟩
  · have := (factorLaws K span).1; have := K.positive; linarith
  · dsimp [base,sharedBankBase]; omega
  · intro pc op h
    exact covers registerBound (List.mem_of_getElem? h)
  · intro w pc op hw h
    exact readOperands (List.mem_of_getElem? h) (literals hw)
  · intro pc op h _
    have le := covers Q (List.mem_of_getElem? h)
    change Q op ≤ span; dsimp [span]; omega
  · intro pc op h hmute
    have hm := List.mem_of_getElem? h
    have le := covers prefixSize hm
    have bank := covers bankBound hm
    cases op with
    | core _ | fetch _ _ _ | count _ _ => contradiction
    | put b key src =>
      have hb : b < B := by change b+1 ≤ B at bank; omega
      have max := K.bound b hb (span*pc+(sharedPutPrefix key src).length) (span*(pc+1))
      change (sharedPutPrefix key src).length ≤ _ at le
      simp only [compileCode,List.length_append]
      dsimp only [span] at *; omega
    | pop b =>
      have hb : b < B := by change b+1 ≤ B at bank; omega
      have max := K.bound b hb (span*pc+6) (span*(pc+1))
      change 6 ≤ _ at le
      simp only [compileCode,List.length_append,show (sharedPopPrefix R B b (span*(pc+1))).length=6 from rfl]
      dsimp only [span] at *; omega
  · intro pc op _ h
    cases op with
    | core _ | fetch _ _ _ | count _ _ => contradiction
    | put b key src => exact putFront _ _ _
    | pop b => exact popFront _ _ _ _ _
  · intro w hw; exact storage.1 R B w (fit hw)
  · intro w cells m m' _ inv fr; exact storage.2.1 R B w _ _ _ inv fr
  · intro w cells s _ inv
    let b : BankConfig w := ⟨s,cells⟩
    have h := pointSpace storage b s inv
    apply leReal_mono h; gcongr; exact (factorLaws K span).2.2
  · intro w b s _ inv; obtain ⟨st⟩ := inv; exact (storage.2.2 R B w b s st).1
  · intro w b s _ inv; obtain ⟨st⟩ := inv; exact (storage.2.2 R B w b s st).2.2.1
  · intro w ω b s op P hw ho hmute pc v link
    have hm := List.mem_of_getElem? ho
    have reg := covers registerBound hm
    have bl := covers bankBound hm
    have le := covers prefixSize hm
    cases op with
    | core _ | fetch _ _ _ | count _ _ => contradiction
    | put bank key src =>
      have hb : bank < B := by change bank+1 ≤ B at bl; omega
      have rs : src < R := by change max (keyBound key) (src+1) ≤ R at reg; omega
      have keyok : keyFits R w key := by
        cases key with
        | lit a => exact (show a ≤ limit from covers literalBound hm).trans_lt (literals hw)
        | reg i => change max (i+1) (src+1) ≤ R at reg; change i < R; omega
      have short : (sharedPutPrefix key src).length ≤ span := by
        change (sharedPutPrefix key src).length ≤ _ at le; dsimp [span]; omega
      simpa only [bankStep,ho,post,nextBank] using putCase storage K span P ω b s bank src key v pc hb rs (by cases key <;> exact keyok) (kw hw) short link
    | pop bank =>
      have hb : bank < B := by change bank+1 ≤ B at bl; omega
      have short : 6 ≤ span := by change 6 ≤ _ at le; dsimp [span]; omega
      simpa only [bankStep,ho,post,nextBank] using popCase storage K span P ω b s bank v pc hb (by omega) (kw hw) short link
