-- Prove2me | solution 1 for DynBrooks.compile_packed_bank_reads
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:44:17.541051+00:00
-- url     : https://prove2.me/submissions/a2beae18-4a69-490d-9270-c2c42df1de3b

import Definitions.hex_26.hex_c9.Def_DynBrooks_PackedBankMutators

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

private def readSet (dst : ℕ) : Finset ℕ := {0,2,4,6,8,packedCoreReg dst}

private theorem mapOutside {R dst : ℕ} (hm : dst<R) {a : ℕ} (h : ¬packedWorkingReg R a) :
    a∉readSet dst := by
  intro hi
  simp only [readSet,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact h (Or.inl ⟨by decide,by decide⟩) | exact h (Or.inr ⟨_,hm,rfl⟩)

private theorem regOutside {i dst : ℕ} (h : i≠dst) : packedCoreReg i∉readSet dst := by
  unfold readSet packedCoreReg
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem keyWrites (key : BankKey) : Writes {0,6} (packedReadKey key) := by
  cases key with
  | lit n => exact literalWrites _ _
  | reg i =>
    apply writesCons rfl (by simp)
    exact writesZero

private theorem fetchWrites (base bank dst : ℕ) (key : BankKey) (R : ℕ) :
    Writes (readSet dst) (packedReadBody base R (.fetch bank key dst)) := by
  have sk : ({0,6} : Finset ℕ) ⊆ readSet dst := by
    intro a ha; simp only [readSet,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto
  have sa : ({0,8} : Finset ℕ) ⊆ readSet dst := by
    intro a ha; simp only [readSet,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto
  apply writesAdd (writesLarger (keyWrites key) sk)
  apply writesAdd (writesLarger (literalWrites 8 (payloadLane base bank)) sa)
  unfold bankFetchBlock
  repeat first | exact writesZero | apply writesCons rfl (by simp [readSet])

private theorem countWrites (base R bank dst : ℕ) : Writes (readSet dst) (packedReadBody base R (.count bank dst)) := by
  apply writesCons rfl (by simp [readSet])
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

private theorem fetchResult {w : ℕ} {L : BankProgram} (H : PackedBankMutators L)
    (hfetch : SparseFetchSpec) (P : Program) (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w)
    (bank dst : ℕ) (key : BankKey) (hw : H.w₀ ≤ w) (v : PackedRegData H.registers H.valid b s)
    (ops : packedReadOperands w H.banks H.registers (.fetch bank key dst))
    (link : PackedCodeAt P s.pc (packedReadBody H.base H.registers (.fetch bank key dst))) :
    (run P ω s (packedReadBody H.base H.registers (.fetch bank key dst)).length).mem (packedCoreReg dst)=
      b.cells (bank,key.eval b.cpu) := by
  obtain ⟨hb,hr,hkey⟩ := ops
  let K := packedReadKey key
  let lane := payloadLane H.base bank
  let A := packedLiteral 8 lane
  let F := bankFetchBlock (packedCoreReg dst)
  have link' : PackedCodeAt P s.pc (K++(A++F)) := link
  let x := run P ω s K.length
  let y := run P ω x A.length
  have Kcode := leftCode link'
  have Acode := leftCode (rightCode link')
  have Fcode := rightCode (rightCode link')
  have kinfo := straight ω s Kcode rfl (keyWrites key) K.length le_rfl
  have ainfo := straight ω x Acode kinfo.1 (literalWrites 8 lane) A.length le_rfl
  have key' : (y.mem 6).toNat=key.eval b.cpu := by
    rw [ainfo.2.1 6 (by decide)]
    exact keyResult P ω b s key rfl v hkey Kcode
  have raw : y.mem 8=BitVec.ofNat w lane := literalWord P ω 8 lane (by decide) x Acode kinfo.1
  have valid : H.valid w b.cells y.mem := by
    apply H.preserve hw v.cells
    intro a ha
    have hh := mapOutside hr ha
    have hk : a∉({0,6} : Finset ℕ) := by
      simp only [readSet,Finset.mem_insert,Finset.mem_singleton] at hh ⊢; tauto
    have hl : a∉({0,8} : Finset ℕ) := by
      simp only [readSet,Finset.mem_insert,Finset.mem_singleton] at hh ⊢; tauto
    exact (ainfo.2.1 a hl).trans (kinfo.2.1 a hk)
  have view := H.payload b y hw valid
  have small : lane <2^w := by
    have h := (view bank hb 0 (Nat.two_pow_pos w)).1
    unfold payloadAddress at h
    change payloadLane H.base bank<_
    omega
  have r8 : (y.mem 8).toNat=payloadLane H.base bank := by rw [raw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have cutoff := H.regSpace
  have dest : 10≤packedCoreReg dst ∧ packedCoreReg dst %2=0 ∧ packedCoreReg dst <2*H.base := by
    unfold packedCoreReg; omega
  have h := hfetch P (s.pc+K.length+A.length) (packedCoreReg dst) H.base H.banks bank Fcode
    dest.1 dest.2.1 dest.2.2 hb w ω y b.cells (by have := H.positive; omega) ainfo.1 r8 view
  change (run P ω s (K++(A++F)).length).mem (packedCoreReg dst)=_
  rw [List.length_append,List.length_append,forward,forward]
  change (run P ω y 8).mem (packedCoreReg dst)=_
  rw [h.1,key']

private theorem countResult {w : ℕ} {L : BankProgram} (H : PackedBankMutators L)
    (P : Program) (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (bank dst : ℕ)
    (hw : H.w₀ ≤ w) (v : PackedRegData H.registers H.valid b s)
    (ops : packedReadOperands w H.banks H.registers (.count bank dst))
    (link : PackedCodeAt P s.pc (packedReadBody H.base H.registers (.count bank dst))) :
    (run P ω s (packedReadBody H.base H.registers (.count bank dst)).length).mem (packedCoreReg dst)=
      BitVec.ofNat w (bankKeys b bank).card := by
  let a := packedCountReg H.registers bank
  have hi : P[s.pc]?=some (.bor (packedCoreReg dst) a a) := by
    simpa [a,packedReadBody] using link 0 (by simp [packedReadBody])
  change (step P ω s).mem (packedCoreReg dst)=_
  simp [step,hi,Config.assign,a,H.counts b s hw v.cells _ ops.1]

private def codeFor {L : BankProgram} (H : PackedBankMutators L) (pc : ℕ) (op : BankInstr) : Program :=
  match op with
  | .fetch .. | .count .. => packedReadBody H.base H.registers op ++ [.jmp (H.span*(pc+1))]
  | _ => H.code pc op

private def result {w} {L : BankProgram} (H : PackedBankMutators L) (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) : Prop :=
  let b' := bankStep L ω b
  let j := b.cells.support.card
  let j' := b'.cells.support.card
  let cap := bankFits H.E w j ∧ bankFits H.E w j'
  ((∀ n, ¬IsCompleted P (run P ω s n)) ∧ ¬cap) ∨ ∃ t : ℕ, 0<t ∧
    (run P ω s t).pc=H.span*b'.cpu.pc ∧ PackedRegData H.registers H.valid b' (run P ω s t) ∧
    (∀ u<t, ¬IsCompleted P (run P ω s u)) ∧
    (cap → (t : ℝ) ≤ H.C*((Nat.clog 2 (max j j'+2) : ℝ)+1)^2 ∧
      ∀ u≤t, LeReal (usedCells (run P ω s u)) (H.C*(1+max j j')))

private theorem endRead {w} {L : BankProgram} (H : PackedBankMutators L) (P : Program) (ω : ℕ → BitVec w)
    (b : BankConfig w) (s : Config w) (dst : ℕ) (word : BitVec w) (X : Program)
    (hw : H.w₀ ≤ w) (v : PackedRegData H.registers H.valid b s) (hreg : dst<H.registers)
    (source : bankStep L ω b = {b with cpu:=b.cpu.assign dst word})
    (link : PackedCodeAt P s.pc (X++[.jmp (H.span*(b.cpu.pc+1))]))
    (writes : Writes (readSet dst) X) (size : X.length+1≤H.span)
    (hwrd : (run P ω s X.length).mem (packedCoreReg dst)=word) : result H P ω b s := by
  let n := X.length
  let y := run P ω s n
  let done := H.span*(b.cpu.pc+1)
  have linked := leftCode link
  have info := straight ω s linked rfl writes n le_rfl
  have jmp : P[y.pc]?=some (.jmp done) := by
    rw [info.1]
    simpa [n,done] using rightCode link 0 (by simp)
  have exitpc : step P ω y={y with pc:=done} := by unfold step; rw [jmp]
  have frameAt (i : ℕ) (hi : i≤n) : H.valid w b.cells (run P ω s i).mem :=
    H.preserve hw v.cells fun a ha => (straight ω s linked rfl writes i hi).2.1 a (mapOutside hreg ha)
  have valid := frameAt n le_rfl
  unfold result
  rw [source]
  refine Or.inr ⟨n+1,by omega,?_,?_,?_,?_⟩
  · rw [next]
    change (step P ω y).pc=done
    rw [exitpc]
  · rw [next]
    change PackedRegData H.registers H.valid {b with cpu:=b.cpu.assign dst word} (step P ω y)
    rw [exitpc]
    refine ⟨?_,valid,info.2.2.1.trans v.input,info.2.2.2.1.trans v.output,info.2.2.2.2.trans v.coins⟩
    intro i hi
    change y.mem (packedCoreReg i)=Function.update b.cpu.mem dst word i
    by_cases h : i=dst
    · subst i
      simpa using hwrd
    · rw [Function.update_of_ne h,info.2.1 _ (regOutside h),v.regs _ hi]
  · intro j hj
    by_cases h : j<n
    · exact simpleReadNever ω s linked rfl writes j h
    · have eq : j=n := by omega
      subst j
      rintro ⟨⟨a,ha⟩,_⟩
      change P[y.pc]?=some (.read a) at ha
      rw [jmp] at ha
      cases ha
  · intro _
    simp only [max_self]
    refine ⟨?_,?_⟩
    · have cost : ((n+1 : ℕ) : ℝ) ≤ H.C := (Nat.cast_le.mpr size).trans H.factor
      have positive : 0 ≤ H.C := (Nat.cast_nonneg H.span).trans H.factor
      have a : ∀ k : ℕ, (1 : ℝ) ≤ ((k : ℝ)+1)^2 := by
        intro k; nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]
      exact cost.trans (le_mul_of_one_le_right positive (a _))
    · intro i hi
      by_cases last : i≤n
      · exact H.space hw (frameAt i last)
      · have eq : i=n+1 := by omega
        subst i
        rw [next]
        change LeReal (usedCells (step P ω y)) _
        rw [exitpc]
        exact H.space hw (s:={y with pc:=done}) valid

private theorem readFront (X : Program) (S : Finset ℕ) (done : ℕ) (h : Writes S X) :
    0 < (X++[Instr.jmp done]).length ∧ ∀ a, (X++[Instr.jmp done])[0]?≠some (.read a) := by
  refine ⟨by simp,?_⟩
  intro a ha
  rcases List.mem_append.mp (List.mem_of_getElem? ha) with hm|hm
  · obtain ⟨dst,_,he⟩ := h _ hm
    cases he
  · simp at hm

theorem solution (hfetch : SparseFetchSpec) (L : BankProgram) (H : PackedBankMutators L) :
    Nonempty (PackedBankHandlers L) := by
  refine ⟨{ span := H.span, registers := H.registers, E := H.E, w₀ := H.w₀, C := H.C
            code := codeFor H, valid := H.valid, width := H.width, factor := ?_, bound := H.bound
            size := ?_, entry := ?_, zero := H.zero, preserve := ?_, space := H.space, execute := ?_ }⟩
  · exact (show (2 : ℝ) ≤ H.span by exact_mod_cast H.width).trans H.factor
  · intro pc op ho hbank
    cases op with
    | core _ => contradiction
    | fetch bank key dst | count bank dst =>
      simpa [codeFor] using H.readSize _ _ ho trivial
    | put bank key src | pop bank => exact H.writeSize _ _ ho trivial
  · intro pc op ho hbank
    cases op with
    | core _ => contradiction
    | fetch bank key dst => exact readFront _ _ _ (fetchWrites _ _ _ _ _)
    | count bank dst => exact readFront _ _ _ (countWrites _ _ _ _)
    | put bank key src | pop bank => exact H.writeEntry _ _ ho trivial
  · intro w cells mem hw hv i hi x
    apply H.preserve hw hv
    intro a ha
    apply Function.update_of_ne
    rintro rfl
    exact ha (Or.inr ⟨i,hi,rfl⟩)
  · intro w ω b s op P hw ho hbank hpc v link
    change result H P ω b s
    cases op with
    | core _ => contradiction
    | put bank key src | pop bank => exact H.execute ω b s _ P hw ho trivial hpc v link
    | fetch bank key dst =>
      have ops := H.operands w _ _ hw ho
      apply endRead H P ω b s dst (b.cells (bank,key.eval b.cpu)) (packedReadBody H.base H.registers (.fetch bank key dst))
        hw v ops.2.1 (by simp [bankStep,ho]) link (fetchWrites _ _ _ _ _) (H.readSize _ _ ho trivial)
      exact fetchResult H hfetch P ω b s bank dst key hw v ops (leftCode link)
    | count bank dst =>
      have ops := H.operands w _ _ hw ho
      apply endRead H P ω b s dst (BitVec.ofNat w (bankKeys b bank).card) (packedReadBody H.base H.registers (.count bank dst))
        hw v ops.2 (by simp [bankStep,ho]) link (countWrites _ _ _ _) (H.readSize _ _ ho trivial)
      exact countResult H P ω b s bank dst hw v ops (leftCode link)
