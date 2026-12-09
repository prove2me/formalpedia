-- Prove2me | solution 1 for DynBrooks.installed_bank_branch_targets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:36:19.583981+00:00
-- url     : https://prove2.me/submissions/e295c344-95c0-4210-a517-9d5bb611eba2

import Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches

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


private theorem splitSign {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.neg r yes no).emit e)) :
    BankBranchLabels P e yes no ∧
    run P ω s 1={s with pc:=if (s.mem r).msb then e+1+no.size+1 else e+1} := by
  let n := e+1
  let jump := n+no.size
  let y := jump+1
  let z := y+yes.size
  have shape : (RelocatableBankBlock.neg r yes no).emit e=[.bltz r y]++(no.emit n++([.jmp z]++yes.emit y)) := by
    simp [RelocatableBankBlock.neg,n,jump,y,z,List.append_assoc]
  have has := shape ▸ link
  have op : P[e]?=some (.bltz r y) := by simpa using leftCode has 0 (by simp)
  have tail : PackedCodeAt P n (no.emit n++([.jmp z]++yes.emit y)) := rightCode has
  have edge : PackedCodeAt P jump ([.jmp z]++yes.emit y) := by simpa only [no.length] using rightCode tail
  have jmp : P[jump]?=some (.jmp z) := by simpa using leftCode edge 0 (by simp)
  have arms : BankBranchLabels P e yes no := ⟨leftCode tail,jmp,rightCode edge⟩
  refine ⟨arms,?_⟩
  change step P ω s=_
  cases test : (s.mem r).msb <;> simp only [step,pc,op,test,Bool.false_eq_true,if_false,if_true]; rfl

private def testCode (r : ℕ) : Program := [.one 0,.udiv 2 r r,.sub 2 2 0]

private theorem splitZero {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (r0 : r≠0) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.zero r yes no).emit e)) :
    BankBranchLabels P (e+3) yes no ∧
    let d := run P ω s 4
    d.pc=(if s.mem r=0 then (e+3)+1+no.size+1 else (e+3)+1) ∧
    (∀ a, a≠0 → a≠2 → d.mem a=s.mem a) ∧ ∀ u<4, (run P ω s u).pc=e+u := by
  have has : PackedCodeAt P e (testCode r++(RelocatableBankBlock.neg 2 yes no).emit (e+3)) := link
  have pre := leftCode has
  have op0 : P[e]?=some (.one 0) := by simpa [testCode] using pre 0 (by simp [testCode])
  have op1 : P[e+1]?=some (.udiv 2 r r) := by simpa [testCode] using pre 1 (by simp [testCode])
  have op2 : P[e+2]?=some (.sub 2 2 0) := by simpa [testCode] using pre 2 (by simp [testCode])
  let v := s.mem r
  let flag := v/v
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 flag
  let s3 := s2.assign 2 (flag-1)
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have p3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]; simp only [step,p1,op1]
    have w : s1.mem r=v := by simp [s1,Config.assign,r0,v]
    rw [w,BitVec.udiv_eq]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]; simp only [step,p2,op2]
    have f : s2.mem 2=flag := by simp [s2,Config.assign]
    have o : s2.mem 0=1 := by simp [s2,s1,Config.assign]
    rw [f,o]
  have split := splitSign P (e+3) 2 yes no ω s3 p3 (rightCode has)
  have toBranch : run P ω s 4=run P ω s3 1 := by rw [show 4=3+1 from rfl,forward,r3]
  have bit : (s3.mem 2).msb=decide (v=0) := by
    have mask : s3.mem 2=flag-1 := by simp [s3,Config.assign]
    rw [mask]; by_cases zero : v=0
    · have f : flag=0 := by simp [flag,zero]
      have h : (0 : BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
      rw [f,h,BitVec.msb_allOnes hw,decide_eq_true zero]
    · have f : flag=1 := by
        dsimp only [flag]; rw [BitVec.udiv_self]
        have ne : (v == 0#w)=false := beq_eq_false_iff_ne.mpr zero
        rw [ne]; rfl
      rw [decide_eq_false zero,f,show (1 : BitVec w)-1=0 by simp]; simp
  refine ⟨split.1,?_,?_,?_⟩
  · rw [toBranch,split.2]; change (if (s3.mem 2).msb then _ else _)=_
    rw [bit]; change (if decide (v=0) then _ else _)=(if v=0 then _ else _); simp
  · intro j h0 h2; rw [toBranch,split.2]; change s3.mem j=s.mem j; simp [s3,s2,s1,Config.assign,h0,h2]
  · intro u hu
    have writes : Writes ({0,2} : Finset ℕ) (testCode r) := by repeat first | exact writesZero | apply writesCons rfl (by decide)
    exact (straight ω s pre pc writes u (by change u ≤ 3; omega)).1

theorem solution : InstalledBankBranchesSpec :=
  ⟨fun P e r yes no _ ω s => splitSign P e r yes no ω s,fun P e r yes no _ ω s => splitZero P e r yes no ω s⟩
