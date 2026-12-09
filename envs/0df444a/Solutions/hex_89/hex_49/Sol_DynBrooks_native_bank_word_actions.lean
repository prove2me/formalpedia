-- Prove2me | solution 1 for DynBrooks.native_bank_word_actions
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:08.353476+00:00
-- url     : https://prove2.me/submissions/523b69de-8b8d-4e31-80c2-d5cc81d022b2

import Definitions.hex_ea.hex_5f.Def_DynBrooks_NativeWordActions

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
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
private theorem literalMemory {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (r n : ℕ) (nz : r≠0)
    (pc : s.pc=e) (link : PackedCodeAt P e (packedLiteral r n)) :
    (run P ω s (packedLiteral r n).length).mem=BankWordAction.applyMem (.literal r n) s.mem := by
  let L := packedLiteral r n
  let t := run P ω s L.length
  have frame := (straight ω s link pc (literalWrites r n) L.length le_rfl).2.1
  have val := literalWord P ω r n nz s link pc
  let head : Program := [.sub r r r,.one 0]
  have code : PackedCodeAt P e (head++packedLiteralDigits r n) := link
  have beg := leftCode code
  have op0 : P[e]?=some (.sub r r r) := by simpa [head] using beg 0 (by simp [head])
  have op1 : P[e+1]?=some (.one 0) := by simpa [head] using beg 1 (by simp [head])
  let s1 := s.assign r 0
  let s2 := s1.assign 0 1
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp [step,pc,op0,s1]
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have r2 : run P ω s 2=s2 := by rw [next s 1,r1]; simp only [step,p1,op1,s2]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have small : L.length=2+(packedLiteralDigits r n).length := by simp [L,packedLiteral]; omega
  have zero : t.mem 0=1 := by
    change (run P ω s L.length).mem 0=_
    rw [small,forward,r2]
    have f := (straight ω s2 (rightCode code) p2 (digitWrites r n) _ le_rfl).2.1 0 (by simpa using Ne.symm nz)
    exact f.trans (by simp [s2,Config.assign])
  funext a
  change t.mem a=Function.update (Function.update s.mem 0 1) r (BitVec.ofNat w n) a
  by_cases same : a=r
  · subst a; simpa only [Function.update_self] using val
  · rw [Function.update_of_ne same]; by_cases isZero : a=0
    · subst a; simpa only [Function.update_self] using zero
    · rw [Function.update_of_ne isZero]; exact frame a (by simp [same,isZero])

private theorem single (op : BankWordAction) (valid : op.valid) {w} (P : Program) (e : ℕ)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e) (link : PackedCodeAt P e op.emit) :
    (run P ω s op.emit.length).mem=op.applyMem s.mem ∧
    ∀u ≤ op.emit.length,(run P ω s u).pc=e+u := by
  cases op with
  | literal d n =>
    exact ⟨literalMemory P ω s d n valid pc link,fun u hu => (straight ω s link pc (literalWrites d n) u hu).1⟩
  | _ =>
    have l := link 0 (by simp [BankWordAction.emit])
    simp only [Nat.add_zero,BankWordAction.emit,List.getElem?_cons_zero] at l
    constructor
    · change (step P ω s).mem=_
      simp only [step,pc,l,PhysicalBankChanges.wordCopy,BankWordAction.applyMem,Config.assign,BitVec.or_self]
    · intro u hu; change u ≤ 1 at hu
      interval_cases u
      · change s.pc=e+0; simpa only [Nat.add_zero] using pc
      · change (step P ω s).pc=e+1
        simp only [step,pc,l,PhysicalBankChanges.wordCopy,Config.assign]

theorem solution : NativeWordActionsSpec := by
  intro ops valid
  induction ops with
  | nil =>
    intro P e w ω s pc _
    refine ⟨rfl,?_⟩
    intro u hu; change u ≤ 0 at hu; obtain rfl : u=0 := by omega
    change s.pc=e+0; simpa only [Nat.add_zero] using pc
  | cons op ops ih =>
    intro P e w ω s pc link
    let X := op.emit
    let Y := BankWordAction.code ops
    have pieces : BankWordAction.code (op::ops)=X++Y := rfl
    rw [pieces] at link ⊢
    let d := run P ω s X.length
    have h := single op (valid _ (by simp)) P e ω s pc (leftCode link)
    have dword : d.mem=op.applyMem s.mem := h.1
    have dpc : d.pc=e+X.length := h.2 _ le_rfl
    have tail := ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)) P (e+X.length) w ω d dpc (rightCode link)
    constructor
    · rw [List.length_append,forward]
      exact tail.1.trans (congrArg (BankWordAction.execute ops) dword)
    · intro u hu; rw [List.length_append] at hu
      by_cases small : u ≤ X.length
      · exact h.2 u small
      · let j := u-X.length
        have uj : u=X.length+j := by dsimp [j]; omega
        have lim : j ≤ Y.length := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using tail.2 j lim
