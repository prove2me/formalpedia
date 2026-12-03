-- Prove2me | solution 1 for ExactPatternStream.MachineProof.packet_public_text_on_input
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:50:43.3052+00:00
-- url     : https://prove2.me/submissions/101f2a04-aa85-4f21-b081-b22c04db6329

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_20.hex_60.Thm_ExactPatternStream_ImplementationProof_learnPattern_correct
import Theorems.hex_6f.hex_34.Thm_ExactPatternStream_ImplementationProof_matcher_pulses_exact

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

end ExactPatternStream.MachineProof
end

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

end ExactPatternStream.MachineProof
end

/- Stage.MainGlue -/
section
namespace ExactPatternStream.MainProof

open ExactPatternStream MeasureTheory
open scoped ENNReal

theorem answers_eq_map {σ : ℕ} (P T : List (Fin σ)) (M : Finset ℤ) :
    answersOf P T M = (List.range (T.length + 1 - P.length)).map
      (fun a : ℕ => if (a : ℤ) ∈ M then 1 else 0) := by
  generalize he : T.length + 1 - P.length = n
  unfold answersOf
  rw [he]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (if (a : ℤ) ∈ M then 1 else 0)) ih

end ExactPatternStream.MainProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_step {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (ω : ℕ → BitVec w) (c : Config w) (below : c.pc< s) :
    step P ω (atBase b c)=atBase b (step Q ω c) := by
  have inst:=contains c.pc below
  cases eqn : Q[c.pc]? with
  | none => simp [step,atBase,inst,eqn]
  | some I =>
    simp only [eqn,Option.map_some] at inst
    cases I <;> simp only [step,atBase,inst,eqn,offsetInstr,Config.assign]
    all_goals first | rfl | simp [Nat.add_assoc]
    all_goals split <;> rfl

private theorem lemma92InlineBoundary_frozen {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (h : step Q ω c=c) (t : ℕ) : run Q ω c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,ih,h]

theorem inline_to_boundary {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length ≤ s+1) (atExit : Q[s]?=none ∨ Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=s) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  classical
  have ex : ∃ t,(run Q ω c t).pc=s := ⟨t,atT ▸ exitPC⟩
  let k:=Nat.find ex
  have hit : (run Q ω c k).pc=s := Nat.find_spec ex
  have kt : k≤ t := Nat.find_min' ex (atT ▸ exitPC)
  have track {j l : ℕ} (hj : j≤ l) (h : step Q ω (run Q ω c j)=run Q ω c j) :
      run Q ω c l=run Q ω c j := by
    rw [show l=j+(l-j) by omega,run_add,lemma92InlineBoundary_frozen ω _ h]
  have same : run Q ω c k=d :=
    (track kt (by rcases atExit with h|h <;> simp [step,hit,h])).symm.trans atT
  have below (j : ℕ) (hj : j< k) : (run Q ω c j).pc< s := by
    have ne : (run Q ω c j).pc≠s := Nat.find_min ex hj
    by_contra! ge
    have bound : Q.length≤(run Q ω c j).pc := by omega
    have stuck := track hj.le (by simp [step,List.getElem?_eq_none bound])
    exact ne (stuck ▸ hit)
  have states (j : ℕ) (hj : j≤ k) : run P ω (atBase b c) j=atBase b (run Q ω c j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ,run_succ,ih (by omega),atBoundary_step contains ω _ (below j (by omega))]
  exact ⟨k,kt,(states k le_rfl).trans (congrArg (atBase b) same),states⟩

theorem inline_to_end {P Q : Program} {b w : ℕ} (contains : AtBoundary P Q b Q.length)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=Q.length) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) :=
  inline_to_boundary contains (Nat.le_succ _) (.inl (List.getElem?_eq_none le_rfl)) ω c d t atT exitPC

end ExactPatternStream.MachineProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.PartialCompletion -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory
open scoped ENNReal

private theorem lemma92PartialCompletion_step_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.output <+: (step Q ω c).output := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp only [step,hi,Config.assign] <;>
      first | exact List.prefix_refl _ | exact ⟨_,rfl⟩ | split <;> simp [Config.assign]

private theorem lemma92PartialCompletion_complete_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c d : Config w)
    (h : complete Q ω c=some d) : c.output <+: d.output := by
  obtain ⟨hd,t,rfl⟩ := (complete_iff Q ω c d).mp h
  clear h hd
  induction t with
  | zero => exact List.prefix_refl _
  | succ t ih => rw [run_succ]; exact ih.trans (lemma92PartialCompletion_step_output_prefix Q ω _)

theorem stream_output_prefix {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ → BitVec w)
    {j l : ℕ} (hjl : j≤ l) {c d : Config w}
    (hc : streamState Q P T ω j=some c) (hd : streamState Q P T ω l=some d) :
    c.output <+: d.output := by
  induction l generalizing d with
  | zero => have := Nat.eq_zero_of_le_zero hjl; subst j; rw [hc] at hd; cases hd; rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hjl with rfl | hj
    · rw [hc] at hd; cases hd; rfl
    · rw [streamState] at hd
      cases hpre : streamState Q P T ω l with
      | none => simp [hpre] at hd
      | some pre =>
        simp only [hpre,Option.bind_some] at hd
        exact (ih (by omega) hpre).trans (lemma92PartialCompletion_complete_output_prefix Q ω (feed pre [(streamWords P T).getD l 0]) d hd)

end ExactPatternStream.MachineProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

private theorem lemma92TriggerCircuit_trigger_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval triggerOps m
    let u:=eqWord (m 0) (m 1)
    let v:=eqWord (m 0) (m 2)
    let same:=eqWord (m 4) (m 3)
    let sat:=eqWord (m 4) (m 3+1)
    z 4=u*((m 4+1)-sat) ∧ z 5=u*m 5+(1-u)*m 7 ∧ z 14=v*(same*m 5+sat*m 6) := by
  let cmp := fun (x y : BitVec w) => m 8 - (x ^^^ y)/(x ^^^ y)
  let u := cmp (m 0) (m 1)
  let v := cmp (m 0) (m 2)
  let same := cmp (m 4) (m 3)
  let sat := cmp (m 4) (m 3+m 8)
  have h4 : regEval triggerOps m 4 = u*((m 4+m 8)-sat) := rfl
  have h5 : regEval triggerOps m 5 = u*m 5+(m 8-u)*m 7 := rfl
  have h14 : regEval triggerOps m 14 = v*(same*m 5+sat*m 6) := rfl
  simpa only [u,v,same,sat,cmp,one,eqWord] using And.intro h4 (And.intro h5 h14)

theorem trigger_registers {w c : ℕ} (mem : ℕ→BitVec w) (q : TriggerState c) (u v a : Label)
    (eu : mem 0=mem 1 ↔ a=u) (ev : mem 0=mem 2 ↔ a=v)
    (cnt : mem 3=BitVec.ofNat w c) (runlen : mem 4=BitVec.ofNat w q.1.val)
    (old : mem 5=bitWord w q.2) (au : mem 6=bitWord w (alphaOf u))
    (aa : mem 7=bitWord w (alphaOf a)) (unit : mem 8=1) (fit : c+1<2^w) :
    let z:=regEval triggerOps mem
    let next:=triggerRead u c q a
    z 4=BitVec.ofNat w next.1.val ∧ z 5=bitWord w next.2 ∧ z 14=bitWord w (triggerHit u v c q a) := by
  obtain ⟨n,b,hit⟩:=lemma92TriggerCircuit_trigger_eval mem unit
  dsimp only at n b hit ⊢
  have le:=q.1.isLt
  have unitCap : mem 3+1=BitVec.ofNat w (c+1) := by rw [cnt,BitVec.ofNat_add];rfl
  have word_inj (i j : ℕ) (hi : i<2^w) (hj : j<2^w) : BitVec.ofNat w i=BitVec.ofNat w j ↔ i=j := by
    constructor
    · intro h
      have eqn:=congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eqn
    · rintro rfl; rfl
  have equal : mem 4=mem 3 ↔ q.1.val=c := by rw [cnt,runlen]; exact word_inj _ _ (by omega) (by omega)
  have capped : mem 4=mem 3+1 ↔ q.1.val=c+1 := by rw [unitCap,runlen]; exact word_inj _ _ (by omega) fit
  have transition : triggerRead u c q a =
      if decide (a=u) then (⟨min (q.1.val+1) (c+1),by omega⟩,q.2) else (0,alphaOf a) := by
    simp [triggerRead]
  rw [n,b,hit]
  simp only [eqWord_correct,eu,ev,equal,capped]
  simp only [old,au,aa,runlen,transition,triggerHit]
  rcases lt_trichotomy q.1.val c with lt|eq|gt
  · have neq : q.1.val ≠ c := by omega
    have ns : q.1.val ≠ c+1 := by omega
    have minEq : min (q.1.val+1) (c+1)=q.1.val+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,lt.not_ge,lt.not_gt,neq,ns,minEq,BitVec.ofNat_add]
  · cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add]
  · have eq : q.1.val=c+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add,Nat.min_eq_right (by omega : c+1 ≤ c+1+1)]

theorem trigger_block {w c : ℕ} (Q : Program) (ω : ℕ→BitVec w) (d : Config w)
    (code : ∀ i< triggerOps.length,Q[d.pc+i]?=triggerOps[i]?.map Assignment.instr)
    (q : TriggerState c) (u v a : Label)
    (eu : d.mem 0=d.mem 1 ↔ a=u) (ev : d.mem 0=d.mem 2 ↔ a=v)
    (cnt : d.mem 3=BitVec.ofNat w c) (runlen : d.mem 4=BitVec.ofNat w q.1.val)
    (old : d.mem 5=bitWord w q.2) (au : d.mem 6=bitWord w (alphaOf u))
    (aa : d.mem 7=bitWord w (alphaOf a)) (unit : d.mem 8=1) (fit : c+1<2^w) :
    let last:=run Q ω d triggerOps.length
    let next:=triggerRead u c q a
    last.pc=d.pc+triggerOps.length ∧ last.input=d.input ∧ last.output=d.output ∧
    last.coinPos=d.coinPos ∧ last.written=d.written∪regCells triggerOps ∧
    last.mem 4=BitVec.ofNat w next.1.val ∧ last.mem 5=bitWord w next.2 ∧
      last.mem 14=bitWord w (triggerHit u v c q a) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω triggerOps d code
  dsimp only
  refine ⟨pc,inp,out,coin,wr,?_⟩
  rw [mem]
  exact trigger_registers d.mem q u v a eu ev cnt runlen old au aa unit fit

end ExactPatternStream.MachineProof
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

theorem groupFeed_append (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (P X : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d P
    let x := groupFeed c init step finish p.2.1 p.2.2 X
    groupFeed c init step finish r d (P++X) = (p.1++x.1,x.2) := by
  induction P generalizing r d with
  | nil => simp [groupFeed]
  | cons e P ih =>
    cases e with
    | leaf a => simp [groupFeed,ih]
    | done a => cases r <;> simp [groupFeed,ih]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportLatch -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

private theorem lemma92OnlineReportLatch_new_leaf {p : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (q : ScanState p) (i : LeafItem) :
    let v:=scanStep a pat q i
    newPulse q v = if v.accepted≠q.accepted then [v.raw] else [] := by
  simp only [scanStep,newPulse]
  split <;> simp_all

private theorem lemma92OnlineReportLatch_fresh_list {p : ℕ} (pat : ℕ × ZMod p) (n : ℕ) :
    (scanInit pat n).accepted.toList=if (scanInit pat n).accepted.isSome then [n] else [] := by
  simp only [scanInit]; split <;> simp

theorem latch_correct {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (es : List (LevelEvent LeafItem Label)) (z : ReportLatch p c) (past : List ℕ)
    (old : ∀ t∈past,t≤ z.scan.raw) (valid : z.hit=true ↔ z.scan.raw∈past) :
    let last:=es.foldl (latchStep a pat u) z
    let history:=past++reportEvents a pat u c z.run z.scan es
    (∀ t∈history,t≤ last.scan.raw) ∧ (last.hit=true ↔ last.scan.raw∈history) := by
  induction es generalizing z past with
  | nil => simpa [reportEvents] using And.intro old valid
  | cons e es ih =>
    let z':=latchStep a pat u z e
    let pulse := match e with
      | .leaf i => if startScan u c z.run then newPulse z.scan (scanStep a pat z.scan i) else []
      | .done v => if startScan u c (triggerRead u c z.run v) then (scanInit pat z.scan.raw).accepted.toList else []
    let fired := match e with
      | .leaf i => startScan u c z.run && decide ((scanStep a pat z.scan i).accepted≠z.scan.accepted)
      | .done v => startScan u c (triggerRead u c z.run v) && (scanInit pat z.scan.raw).accepted.isSome
    have clock : z.scan.raw≤ z'.scan.raw := by cases e <;> simp [z',latchStep,scanStep,scanInit]
    have pp : pulse=if fired then [z'.scan.raw] else [] := by
      cases e with
      | leaf i => simp only [pulse,fired,z',latchStep,lemma92OnlineReportLatch_new_leaf]; split_ifs <;> simp_all
      | done v => simp only [pulse,fired,z',latchStep,lemma92OnlineReportLatch_fresh_list]; split_ifs <;> simp_all [scanInit]
    have flag : z'.hit=(z.hit && decide (z.scan.raw=z'.scan.raw) || fired) := by
      cases e <;> simp [z',latchStep,scanStep,scanInit,fired]
    have m : z'.scan.raw∈past ↔ z.hit=true ∧ z.scan.raw=z'.scan.raw := by
      constructor
      · intro h
        have same:=le_antisymm clock (old _ h)
        exact ⟨valid.mpr (same ▸ h),same⟩
      · rintro ⟨yes,same⟩; exact same ▸ valid.mp yes
    have h := ih z' (past++pulse) (by
      intro t ht
      rcases List.mem_append.mp ht with hp|hp
      · exact (old _ hp).trans clock
      · rw [pp] at hp; split at hp <;> simp_all) (by
      rw [flag,List.mem_append,m,pp]
      cases fired <;> simp)
    have unfoldE : reportEvents a pat u c z.run z.scan (e::es)=pulse++reportEvents a pat u c z'.run z'.scan es := by
      cases e <;> rfl
    simpa only [List.foldl_cons,unfoldE,List.append_assoc] using h

theorem latch_on_events {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : TriggerState c) (b : ℕ) (es : List (LevelEvent LeafItem Label)) :
    let z:=es.foldl (latchStep a pat u) (latchInit pat u r b)
    z.hit=true ↔ z.scan.raw∈beginEvents a pat u c r b es := by
  let past:=if startScan u c r then (scanInit pat b).accepted.toList else []
  apply (latch_correct a pat u es (latchInit pat u r b) past ?_ ?_).2
  · intro t ht
    simp only [past,lemma92OnlineReportLatch_fresh_list] at ht
    split_ifs at ht <;> simp_all [latchInit,scanInit]
  · simp only [past,lemma92OnlineReportLatch_fresh_list,latchInit,scanInit]
    split_ifs <;> simp_all

end ExactPatternStream.OnlineReport
end

/- Stage.BareLatch -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem bare_digest_le {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (e : LevelEvent LeafItem Label) (fit : r.digest.1 ≤ pat.1) :
    (bareStep a pat u r e).digest.1 ≤ pat.1 := by
  cases e with
  | done => exact Nat.zero_le _
  | leaf i =>
    change (readItem a pat.1 r.digest i).1 ≤ pat.1
    cases i with
    | one x =>
      simp only [readItem]
      split <;> omega
    | padding n =>
      dsimp [readItem]
      have room : min n (pat.1-r.digest.1) ≤ pat.1-r.digest.1 := Nat.min_le_right _ _
      omega

private theorem lemma92BareLatch_valid_start {p : ℕ} (pat : ℕ × ZMod p) (b : ℕ) : lemma92BareLatch_Valid pat (scanInit pat b) := by
  intro h
  change 0< pat.1 at h
  have ne : ((0,0):ℕ × ZMod p)≠pat := by rintro rfl; omega
  simp [scanInit,ne]

private theorem lemma92BareLatch_item_mono {p : ℕ} (a : ZMod p) (n : ℕ) (q : ℕ × ZMod p) (x : LeafItem) :
    q.1 ≤ (readItem a n q x).1 := by
  cases x with
  | one x => simp only [readItem]; split <;> simp
  | padding n => exact Nat.le_add_right .. 

private theorem lemma92BareLatch_bare_transition {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : ReportLatch p c) (x : LevelEvent LeafItem Label) (valid : lemma92BareLatch_Valid pat r.scan) :
    let z:=latchStep a pat u r x
    lemma92BareLatch_Valid pat z.scan ∧ bare z=bareStep a pat u (bare r) x := by
  cases x with
  | done x =>
    refine ⟨lemma92BareLatch_valid_start pat _,?_⟩
    by_cases h : ((0,0):ℕ × ZMod p)=pat <;> simp [bare,latchStep,bareStep,scanInit,h]
  | leaf x =>
    let d:=readItem a pat.1 r.scan.digest x
    by_cases h : r.scan.digest.1< pat.1 ∧ d=pat
    · have old:=valid h.1
      constructor
      · change d.1< pat.1 → _
        rw [h.2]; simp
      · simp [bare,latchStep,bareStep,scanStep,show r.scan.digest.1< pat.1 ∧ readItem a pat.1 r.scan.digest x=pat from h,old]
    · constructor
      · intro sm
        change d.1< pat.1 at sm
        have prev : r.scan.digest.1< pat.1 := (lemma92BareLatch_item_mono a pat.1 r.scan.digest x).trans_lt sm
        simpa [latchStep,scanStep,show readItem a pat.1 r.scan.digest x=d from rfl,h] using valid prev
      · have fail : ¬(r.scan.digest.1< pat.1 ∧ readItem a pat.1 r.scan.digest x=pat) := h
        simp [bare,latchStep,bareStep,scanStep,fail]

theorem bare_stream {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : TriggerState c) (b : ℕ) (xs : List (LevelEvent LeafItem Label)) :
    xs.foldl (bareStep a pat u) (bareInit pat u r)=bare (xs.foldl (latchStep a pat u) (latchInit pat u r b)) := by
  have all (s : ReportLatch p c) (h : lemma92BareLatch_Valid pat s.scan) :
      xs.foldl (bareStep a pat u) (bare s)=bare (xs.foldl (latchStep a pat u) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨ok,eqn⟩:=lemma92BareLatch_bare_transition a pat u s x h
      simpa only [List.foldl_cons,←eqn] using ih _ ok
  calc
    _ = xs.foldl (bareStep a pat u) (bare (latchInit pat u r b)) := by
      congr 1
      by_cases e : ((0,0):ℕ × ZMod p)=pat <;> simp [bareInit,bare,latchInit,scanInit,e]
    _ = _ := all _ (lemma92BareLatch_valid_start pat b)

end ExactPatternStream.OnlineReport
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

private theorem lemma92ReportCompletionRAM_word_mul {w : ℕ} (a b : Bool) :
    bitWord w a * bitWord w b = bitWord w (a && b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92ReportCompletionRAM_word_or {w : ℕ} (a b : Bool) :
    bitWord w a ||| bitWord w b = bitWord w (a || b) := by
  cases a <;> cases b <;> simp [bitWord]

theorem scan_eligibility_cases {c : ℕ} (u : Label) (q : TriggerState c) :
    startScan u c q =
      ((decide (q.1.val = c) && q.2) || (decide (q.1.val = c+1) && alphaOf u)) := by
  have bound := q.1.isLt
  rcases lt_trichotomy q.1.val c with lt | eq | gt
  · have diff : q.1.val ≠ c+1 := by omega
    simp [startScan,lt.not_ge,lt.ne,diff]
  · simp [startScan,eq]
  · have eq : q.1.val = c+1 := by omega
    simp [startScan,eq,Nat.le_succ]

private theorem lemma92ReportCompletionRAM_reported_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    let z := regEval doneReportOps m
    z 17 = 0 ∧ z 18 = 0 ∧
      z 16 = m 16 ||| (((eqWord (m 4) (m 3) * m 5) |||
        (eqWord (m 4) (m 3+1) * m 6)) * eqWord (m 19) 0 * eqWord (m 20) 0) := by
  simp [regEval,doneReportOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

theorem done_report_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ i < doneReportOps.length,Q[z.pc+i]? = doneReportOps[i]?.map Assignment.instr)
    (pat : ℕ × ZMod p) (u : Label) (q : TriggerState c) (hit : Bool)
    (count : (z.mem 3).toNat = c) (len : (z.mem 4).toNat = q.1.val)
    (boundary : z.mem 5 = bitWord w q.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (flag : z.mem 16 = bitWord w hit)
    (patlen : (z.mem 19).toNat = pat.1) (patval : (z.mem 20).toNat = pat.2.val)
    (hw : 0 < w) (fit : c+1 < 2^w) :
    let d := run Q ω z doneReportOps.length
    d.pc = z.pc+doneReportOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells doneReportOps ∧
    d.mem 17 = 0 ∧ d.mem 18 = 0 ∧
    d.mem 16 = bitWord w (hit || (startScan u c q && decide ((0,0) = pat))) ∧
    (∀ i, i ∉ regCells doneReportOps → d.mem i = z.mem i) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω doneReportOps z code
  obtain ⟨zeroLen,zeroVal,answer⟩ := lemma92ReportCompletionRAM_reported_words z.mem unit
  have words (x y : BitVec w) : (x = y) ↔ x.toNat = y.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have zero : (0 : BitVec w).toNat = 0 := rfl
  have plus : (z.mem 3+1).toNat = c+1 := by
    rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt fit]
  have eqc : (z.mem 4 = z.mem 3) ↔ q.1.val = c := by rw [words,len,count]
  have eqs : (z.mem 4 = z.mem 3+1) ↔ q.1.val = c+1 := by rw [words,len,plus]
  have eqn : (z.mem 19 = 0) ↔ 0 = pat.1 := by rw [words,patlen,zero,eq_comm]
  have eqv : (z.mem 20 = 0) ↔ 0 = pat.2 := by
    rw [words,patval,zero]
    constructor
    · intro h
      apply ZMod.val_injective p
      rw [ZMod.val_zero,h]
    · intro h
      rw [← h,ZMod.val_zero]
  dsimp only at pc mem inp out coin wr zeroLen zeroVal answer ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem]; exact zeroLen,by rw [mem]; exact zeroVal,?_,?_⟩
  · rw [mem,answer,eqWord_correct,eqWord_correct,eqWord_correct,eqWord_correct]
    simp only [eqc,eqs,eqn,eqv,boundary,alpha,flag,lemma92ReportCompletionRAM_word_mul,lemma92ReportCompletionRAM_word_or,scan_eligibility_cases]
    cases pat with
    | mk l v =>
      by_cases hl : 0 = l <;> by_cases hv : 0 = v <;> simp [hl,hv]
  · intro i hi
    rw [mem]
    exact regEval_preserves doneReportOps z.mem i hi

theorem report_done_transition {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (pat : ℕ × ZMod p) (a : ZMod p) (r : BareLatch p c) (u x : Label)
    (code : ∀ i < (triggerOps ++ doneReportOps).length,
      Q[z.pc+i]? = ((triggerOps ++ doneReportOps)[i]?).map Assignment.instr)
    (equal : z.mem 0 = z.mem 1 ↔ x = u) (copy : z.mem 2 = z.mem 1)
    (count : z.mem 3 = BitVec.ofNat w c) (len : z.mem 4 = BitVec.ofNat w r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (incoming : z.mem 7 = bitWord w (alphaOf x)) (unit : z.mem 8 = 1)
    (flag : z.mem 16 = bitWord w r.hit)
    (patlen : (z.mem 19).toNat = pat.1) (patval : (z.mem 20).toNat = pat.2.val)
    (hw : 0 < w) (fit : c+1 < 2^w) :
    let d := run Q ω z (triggerOps ++ doneReportOps).length
    let next := bareStep a pat u r (.done x)
    d.pc = z.pc+(triggerOps ++ doneReportOps).length ∧
    d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
    d.written = z.written ∪ (regCells triggerOps ∪ regCells doneReportOps) ∧
    d.mem 4 = BitVec.ofNat w next.run.1.val ∧ d.mem 5 = bitWord w next.run.2 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ regCells triggerOps ∪ regCells doneReportOps → d.mem j = z.mem j) := by
  have first : ∀ i < triggerOps.length,Q[z.pc+i]? = triggerOps[i]?.map Assignment.instr := by
    intro i hi
    simpa only [List.getElem?_append_left hi] using code i (by simp; omega)
  let mid := run Q ω z triggerOps.length
  let q := triggerRead u c r.run x
  obtain ⟨loc,inp,out,coin,wr,runlen,runbound,_⟩ :=
    trigger_block Q ω z first r.run u u x equal (by rwa [copy]) count len boundary alpha incoming unit fit
  obtain ⟨_,mem,_,_,_,_⟩ := reg_circuit Q ω triggerOps z first
  change mid.mem = _ at mem
  change mid.pc = z.pc+triggerOps.length at loc
  have keep (i : ℕ) (hi : i ∉ regCells triggerOps) : mid.mem i = z.mem i := by
    rw [mem]
    apply regEval_preserves _ _ _ hi
  have second : ∀ i < doneReportOps.length,Q[mid.pc+i]? = doneReportOps[i]?.map Assignment.instr := by
    intro i hi
    have h := code (triggerOps.length+i) (by simp; omega)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at h
    simpa only [loc,Nat.add_assoc] using h
  have count' : (mid.mem 3).toNat = c := by
    rw [keep 3 (by decide),count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have runlen' : (mid.mem 4).toNat = q.1.val := by
    have bound := q.1.isLt
    change mid.mem 4 = BitVec.ofNat w q.1.val at runlen
    rw [runlen,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨loc',inp',out',coin',wr',zeroLen,zeroVal,result,keep'⟩ :=
    done_report_block Q ω mid second pat u q r.hit count' runlen' runbound
      ((keep 6 (by decide)).trans alpha) ((keep 8 (by decide)).trans unit)
      ((keep 16 (by decide)).trans flag)
      ((congrArg BitVec.toNat (keep 19 (by decide))).trans patlen)
      ((congrArg BitVec.toNat (keep 20 (by decide))).trans patval) hw fit
  dsimp only
  rw [List.length_append,run_add]
  refine ⟨loc'.trans (by rw [loc,Nat.add_assoc]),inp'.trans inp,out'.trans out,coin'.trans coin,
    wr'.trans (by rw [wr,Finset.union_assoc]),
    (keep' 4 (by decide)).trans runlen,(keep' 5 (by decide)).trans runbound,?_,?_,result,?_⟩
  · change ((run Q ω mid doneReportOps.length).mem 17).toNat = 0
    rw [zeroLen] <;> rfl
  · change ((run Q ω mid doneReportOps.length).mem 18).toNat = (0 : ZMod p).val
    rw [zeroVal,ZMod.val_zero] <;> rfl
  · intro j hj
    have outside : j ∉ regCells triggerOps ∧ j ∉ regCells doneReportOps := by
      simpa only [Finset.mem_union,not_or] using hj
    exact (keep' j outside.2).trans (keep j outside.1)

end ExactPatternStream.MachineProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
end

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

private theorem lemma92FusedLevel_markers_last (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker : Label) (n : ℕ) (d : D) (bit : Bool) :
    groupFeed c (init,false) (groupBitStep step) (fun p=>(finish p.1,p.2))
      n (d,bit) (markerEvents item marker (n+1)) =
      (List.replicate (n+1) (.leaf item)++[.done (finish (addMarkers step marker (n+1) d),true)],
        c+1,(init,false)) := by
  induction n generalizing d bit with
  | zero => rfl
  | succ n ih =>
    have sub:=ih (step d marker) false
    change (LevelEvent.leaf item::(groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).1,
      (groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).2)=_
    rw [sub]
    rfl

theorem fused_packet_correct (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker a : Label) (hit : Bool) (r : ℕ) (d : D) (bit : Bool) :
    let p:=fusedPacket c init step finish marker a hit r d
    groupFeed c (init,false) (groupBitStep step) (fun q=>(finish q.1,q.2)) r (d,bit)
      (padPacket item marker a hit r)=(p.events item,p.remaining,p.state) := by
  cases hit with
  | false => cases r <;> rfl
  | true =>
    cases r with
    | zero => rfl
    | succ n => exact lemma92FusedLevel_markers_last c item init step finish marker n (step d a) false

theorem pad_reset (c : ℕ) : (padResidue c (-1)).val=c+1 := by
  change ((-1:ℤ)%((c:ℤ)+2)).toNat=c+1
  rw [show (-1:ℤ)=(c:ℤ)+1-((c:ℤ)+2) by ring,Int.sub_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fused_countdown (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    (fusedPacket c init step finish marker a hit r.val d).remaining=(padEmit c marker a hit r).2.val := by
  cases hit with
  | true => exact (pad_reset c).symm
  | false =>
    obtain ⟨n,hn⟩:=r
    cases n with
    | zero => exact (pad_reset c).symm
    | succ n =>
      change n=((((n+1:ℕ):ℤ)-1)%((c:ℤ)+2)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

theorem fused_read_correct (u v marker : Label) (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (q : TriggerState c) (r : Fin (c+2)) (d : D×Bool) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q r.val d es=
      (groupFeed c (init,false) (groupBitStep step) (fun z=>(finish z.1,z.2))
        r.val d (padForward u v marker c item q r es)).1 := by
  induction es generalizing q r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      exact congrArg (List.cons (LevelEvent.leaf (α:=B×Bool) x)) (ih q r d)
    | done a =>
      have cp:=fused_packet_correct c item init step finish marker a (triggerHit u v c q a) r.val d.1 d.2
      have count:=fused_countdown c init step finish marker a (triggerHit u v c q a) r d.1
      simp only [fusedRead,padForward,groupFeed_append,cp]
      rw [count,ih]

theorem fused_level (u v marker : Label) (c : ℕ) (item : I) (first : Bool)
    (init : D) (step : D→Label→D) (finish : D→B) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish (triggerStart c first) (c+1) (init,false) es =
      (runLevel u v marker c item first init step finish es).1 := by
  simpa [runLevel,pad_reset] using
    fused_read_correct u v marker c item init step finish (triggerStart c first) (padResidue c (-1)) (init,false) es

end ExactPatternStream.ImplementationProof
end

/- Stage.EventDispatch -/
section
namespace ExactPatternStream.Dispatch

theorem feed_models {S A B R : Type} {h : Handler S A B} {step : S → A → S × List B}
    (ok : Models h step) (sink : R → B → R) (s : S) (r : R) (xs : List A) :
    h.feed sink s r xs=((events step s xs).1,(events step s xs).2.foldl sink r) := by
  induction xs generalizing s r with
  | nil => rfl
  | cons x xs ih =>
    change h.feed sink (h.push sink s r x).1 (h.push sink s r x).2 xs=_
    rw [ok,ih]
    simp only [events,List.foldl_append]

theorem thenDo_models {S T A B C : Type}
    {h : Handler S A B} {k : Handler T B C} {f : S → A → S × List B}
    {g : T → B → T × List C} (hf : Models h f) (hg : Models k g) :
    Models (h.thenDo k) (fun st x =>
      let q := f st.1 x
      let v := events g st.2 q.2
      ((q.1,v.1),v.2)) := by
  intro R sink st acc x
  unfold Handler.thenDo
  dsimp only
  rw [hf]
  have eqn := feed_models hg sink st.2 acc (f st.1 x).2
  change ((_,(k.feed sink st.2 acc (f st.1 x).2).1),(k.feed sink st.2 acc (f st.1 x).2).2)=_
  rw [eqn]

end ExactPatternStream.Dispatch
end

/- Stage.FlatScheduler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

private theorem lemma92FlatScheduler_bypass {I S R : Type} (sink : R→LevelEvent I Label→R) (fs : List (FlatStage I S))
    (item : I) (n : ℕ) (tail : List (LevelEvent I Label)) (acc : R) :
    sweepHandler.feed sink fs acc (List.replicate n (.leaf item)++tail)=
      sweepHandler.feed sink fs (repeatLeaves sink item n acc) tail := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change sweepHandler.feed sink fs (sink acc (.leaf item)) (List.replicate n (.leaf item)++tail)=_
    exact ih _

private theorem lemma92FlatScheduler_sweep_one {I S R : Type} (sink : R→LevelEvent I Label→R) (f : FlatStage I S)
    (fs : List (FlatStage I S)) (acc : R) (e : LevelEvent I Label) :
    let z:=singleFlat f e
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.push sink (f::fs) acc e=(z.1::q.1,q.2) := by
  cases e with
  | leaf _ => rfl
  | done a =>
    let z:=f.update f.state a
    let up:={f with state:=z.1}
    let base:=repeatLeaves sink f.item z.2.1 acc
    let tail:=z.2.2.toList.map (fun v => LevelEvent.done (L:=I) v)
    change (up::(sweep sink fs z.2.2 base).1,(sweep sink fs z.2.2 base).2)=
      (up::(sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).1,
        (sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).2)
    rw [lemma92FlatScheduler_bypass]
    dsimp only [base,tail]
    cases h : z.2.2 with
    | none => cases fs <;> rfl
    | some v => rfl

private theorem lemma92FlatScheduler_sweep_batch {I S R : Type} (sink : R→LevelEvent I Label→R)
    (f : FlatStage I S) (fs : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    let z:=events singleFlat f es
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.feed sink (f::fs) acc es=(z.1::q.1,q.2) := by
  induction es generalizing f fs acc with
  | nil => rfl
  | cons x xs ih =>
    have step:=lemma92FlatScheduler_sweep_one sink f fs acc x
    dsimp only at step
    simp only [Handler.feed,List.foldl_cons,step,events,List.foldl_append]
    apply ih

theorem sweep_correct {I S R : Type} (sink : R→LevelEvent I Label→R)
    (stages : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    (sweepHandler.feed sink stages acc es).2=(flatSequence stages es).foldl sink acc := by
  induction stages generalizing acc es with
  | nil =>
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih => cases e <;> exact ih _
  | cons f fs ih =>
    rw [lemma92FlatScheduler_sweep_batch]; exact ih _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof ImplementationProof

private theorem lemma92OnlineReportRAM_countdown {w : ℕ} (hw : 0< w) (z : BitVec w) (safe : 2*z.toNat<2^w) :
    (z-1#w).msb=decide (z.toNat=0) ∧ (0< z.toNat → (z-1#w).toNat=z.toNat-1) := by
  by_cases zero : z.toNat=0
  · have eqn : z=0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    simp [eqn,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero zero
    have zv : z=BitVec.ofNat w (n+1) := by rw [show n+1=z.toNat by omega,BitVec.ofNat_toNat]; simp
    have e : z-1#w=BitVec.ofNat w n := by rw [zv,BitVec.ofNat_add]; simp
    have cap : n<2^w := by omega
    have mag : (BitVec.ofNat w n).toNat=n := by simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
    have sign : (BitVec.ofNat w n).msb=false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [mag]; omega)
    rw [e,sign,mag,decide_eq_false zero,hn]
    simp

private theorem lemma92OnlineReportRAM_enterPad {w p : ℕ} (ω : ℕ → BitVec w) (c : Config w) (a x : ZMod p)
    (r limit seen : ℕ) (pc : c.pc=0) (base : (c.mem 1).toNat=a.val)
    (modulus : (c.mem 3).toNat=p) (acc : (c.mem 4).toNat=x.val)
    (remaining : (c.mem 5).toNat=r) (size : (c.mem 8).toNat=seen)
    (bound : (c.mem 9).toNat=limit) (fit : seen≤ limit) :
    lemma92OnlineReportRAM_PadHead (run padFingerprintCode ω c 2) a x r (limit-seen) seen := by
  have ord : c.mem 8≤ c.mem 9 := by rwa [BitVec.le_def,size,bound]
  constructor <;> simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
    pc,Function.update,base,modulus,acc,remaining,size,bound,BitVec.toNat_sub_of_le ord]

set_option maxHeartbeats 800000 in
private theorem lemma92OnlineReportRAM_padAdvance {w p n k seen : ℕ} [NeZero p] (ω : ℕ → BitVec w) (c : Config w)
    (a x : ZMod p) (h : lemma92OnlineReportRAM_PadHead c a x (n+1) (k+1) seen) (hw : 0< w)
    (safeN : 2*(n+1)<2^w) (safeK : 2*(k+1)<2^w) (safeSeen : seen+1<2^w) (safeP : p*p≤2^w) :
    lemma92OnlineReportRAM_PadHead (run padFingerprintCode ω c 10) a (x*a) n k (seen+1) := by
  have left:=lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])
  have right:=lemma92OnlineReportRAM_countdown hw (c.mem 10) (by rwa [h.space])
  rw [h.remaining] at left
  rw [h.space] at right
  have lf : (c.mem 5-1#w).msb=false := by simpa using left.1
  have rf : (c.mem 10-1#w).msb=false := by simpa using right.1
  have ln : (c.mem 5-1#w).toNat=n := by simpa using left.2 (by omega)
  have rn : (c.mem 10-1#w).toNat=k := by simpa using right.2 (by omega)
  have aBound:=ZMod.val_lt a
  have xBound:=ZMod.val_lt x
  have prod:=Nat.mul_le_mul (show x.val+1≤ p by omega) (show a.val+1≤ p by omega)
  have nowrap : x.val*a.val<2^w := by nlinarith
  have mv : ((c.mem 4*c.mem 1)%c.mem 3).toNat=(x*a).val := by
    rw [BitVec.toNat_umod,BitVec.toNat_mul,h.value,h.base,h.modulus,Nat.mod_eq_of_lt nowrap,ZMod.val_mul]
  have sz : (c.mem 8+1#w).toNat=seen+1 := by
    rw [BitVec.toNat_add,h.size,BitVec.toNat_one hw,Nat.mod_eq_of_lt safeSeen]
  constructor <;> simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
    h.pc,h.one,Function.update,lf,rf,h.base,h.modulus,h.value,ln,rn,sz,BitVec.umod_eq,
    Nat.mod_eq_of_lt nowrap,ZMod.val_mul]

private theorem lemma92OnlineReportRAM_padLoop {w p : ℕ} [NeZero p] (ω : ℕ → BitVec w) (a : ZMod p) (hw : 0< w)
    (safeP : p*p≤2^w) (r room seen : ℕ) (x : ZMod p) (c : Config w) (h : lemma92OnlineReportRAM_PadHead c a x r room seen)
    (safeR : 2*r<2^w) (safeRoom : 2*room<2^w) (safeTotal : seen+room<2^w) :
    ∃ t, let z:=run padFingerprintCode ω c t
      z.pc=12 ∧ (z.mem 4).toNat=(x*a^(min r room)).val ∧ (z.mem 8).toNat=seen+min r room := by
  induction r generalizing room seen x c with
  | zero =>
    have test:=(lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])).1
    have stop : (c.mem 5-1#w).msb=true := by simpa [h.remaining] using test
    exact ⟨2,by simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
      h.pc,h.one,stop,h.value,h.size,Function.update]⟩
  | succ r ih =>
    cases room with
    | zero =>
      have test:=(lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])).1
      have test':=(lemma92OnlineReportRAM_countdown hw (c.mem 10) (by rwa [h.space])).1
      have go : (c.mem 5-1#w).msb=false := by simpa [h.remaining] using test
      have stop : (c.mem 10-1#w).msb=true := by simpa [h.space] using test'
      exact ⟨4,by simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
        h.pc,h.one,go,stop,h.value,h.size,Function.update]⟩
    | succ k =>
      have next:=lemma92OnlineReportRAM_padAdvance ω c a x h hw safeR safeRoom (by omega) safeP
      obtain ⟨t,pc,val,size⟩:=ih k (seen+1) (x*a) _ next (by omega) (by omega) (by omega)
      refine ⟨10+t,?_⟩
      rw [run_add]
      refine ⟨pc,?_,?_⟩
      · simpa [Nat.succ_min_succ,pow_succ',mul_assoc] using val
      · simp only [Nat.succ_min_succ] at *
        omega

theorem padding_registers {w p : ℕ} [NeZero p] (ω : ℕ → BitVec w) (c : Config w)
    (a x : ZMod p) (r limit seen : ℕ) (hw : 0< w) (safeP : p*p≤2^w)
    (safeR : 2*r<2^w) (safeLimit : 2*limit<2^w) (fit : seen≤ limit) (pc : c.pc=0)
    (base : (c.mem 1).toNat=a.val) (modulus : (c.mem 3).toNat=p) (acc : (c.mem 4).toNat=x.val)
    (remaining : (c.mem 5).toNat=r) (size : (c.mem 8).toNat=seen) (bound : (c.mem 9).toNat=limit) :
    ∃ t, let z:=run padFingerprintCode ω c t
      z.pc=12 ∧ (z.mem 8).toNat=(readItem a limit (seen,x) (.padding r)).1 ∧
        (z.mem 4).toNat=(readItem a limit (seen,x) (.padding r)).2.val := by
  have initial:=lemma92OnlineReportRAM_enterPad ω c a x r limit seen pc base modulus acc remaining size bound fit
  obtain ⟨t,e,value,len⟩:=lemma92OnlineReportRAM_padLoop ω a hw safeP r (limit-seen) seen x _ initial safeR (by omega) (by omega)
  refine ⟨2+t,?_⟩
  rw [run_add]
  exact ⟨e,len,value⟩

theorem padding_space {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run padFingerprintCode ω c t).written ⊆ c.written∪{4,5,6,7,8,10} := by
  apply run_within
  · intro I h
    simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

end ExactPatternStream.OnlineReport
end

/- Stage.PatternPass -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92PatternPass_from_view (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T U : List ParseTree) (AT AU : List Bool)
    (RP RT RU stackP stackT stackU : List ParseTree) :
    (buildFrom F fuel i w P AP T AT RP RT stackP stackT).map patternView =
      (buildFrom F fuel i w P AP U AU RP RU stackP stackU).map patternView := by
  induction fuel generalizing i w P AP T U AT AU RP RT RU stackP stackT stackU with
  | zero => rfl
  | succ fuel ih =>
    simp only [buildFrom]
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    simp only [List.map_cons,List.cons.injEq]
    exact ⟨rfl,ih ..⟩

theorem pattern_view_independent (F : GroupHash) (P T U : List ℕ) :
    (build F P T).map patternView=(build F P U).map patternView := lemma92PatternPass_from_view F .. 

theorem frozen_independent {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) :
    (seededBuild P [] s).map (freezeLevel a) =
      (seededBuild P T s).map (freezeLevel a) := by
  let f (v : PatternView) : FrozenLevel p :=
    ⟨v.i,v.w,v.c,v.u,v.v,(labels v.nodes).getD 1 default,fR a (leavesOf v.residuals)⟩
  have h := congrArg (List.map f) (pattern_view_independent (seededF s) (rawStr P) [] (rawStr T))
  have hf : f ∘ patternView = freezeLevel a := by funext L; rfl
  simpa only [List.map_map,hf,seededBuild,rawStr,List.map_nil] using h

theorem pattern_height {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) :
    topIndex (seededBuild P [] s)=topIndex (seededBuild P T s) := by
  have h := congrArg List.length (pattern_view_independent (seededF s) (rawStr P) [] (rawStr T))
  simp only [List.length_map] at h
  exact congrArg (fun n : ℕ => n-1) h

end ExactPatternStream.ImplementationProof
end

/- Stage.CascadeRoot -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem frozen_at {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) :
    freezeLevel a (lvl (seededBuild P [] s) j) =
      freezeLevel a (lvl (seededBuild P T s) j) := by
  have h := congrArg (fun l : List (FrozenLevel p) => l.getD j (freezeLevel a default))
    (frozen_independent P T s a)
  simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_map,Option.getD_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.RegisterPlacement -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92RegisterPlacement_place_update {w : ℕ} (ρ : Equiv.Perm ℕ) (f : ℕ→BitVec w) (i : ℕ) (v : BitVec w) :
    (fun a=> Function.update f i v (ρ.symm a))=Function.update (fun a=> f (ρ.symm a)) (ρ i) v := by
  funext a
  obtain ⟨x,rfl⟩:=ρ.surjective a
  by_cases h : x=i <;> simp [Function.update_apply,h]

private theorem lemma92RegisterPlacement_place_assign {w : ℕ} (ρ : Equiv.Perm ℕ) (c : Config w) (i : ℕ) (v : BitVec w) :
    placeConfig ρ (c.assign i v)=(placeConfig ρ c).assign (ρ i) v := by
  simp [placeConfig,Config.assign,lemma92RegisterPlacement_place_update,Finset.image_insert]

theorem place_step {w : ℕ} (ρ : Equiv.Perm ℕ) (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (hp : FixedPointers ρ c Q[c.pc]?) :
    step (Q.map (placeInstr ρ)) ω (placeConfig ρ c)=placeConfig ρ (step Q ω c) := by
  have fetch : (Q.map (placeInstr ρ))[(placeConfig ρ c).pc]?=Q[c.pc]?.map (placeInstr ρ) :=
    List.getElem?_map
  cases h : Q[c.pc]? with
  | none => simp only [step,fetch,h,Option.map_none]
  | some I =>
    rw [h] at hp
    cases I with
    | load i j =>
      change ρ (c.mem j).toNat=(c.mem j).toNat at hp
      have inv : ρ.symm (c.mem j).toNat=(c.mem j).toNat := ρ.injective (by simp [hp])
      simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,inv,Config.assign,lemma92RegisterPlacement_place_update]
    | store i j =>
      change ρ (c.mem i).toNat=(c.mem i).toNat at hp
      simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,hp,Config.assign,lemma92RegisterPlacement_place_update]
    | read i =>
      cases hIn : c.input <;> simp [step,fetch,h,placeInstr,placeConfig,hIn,Config.assign,lemma92RegisterPlacement_place_update]
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,fetch,h,placeInstr,placeConfig,test]
    | _ => simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,Config.assign,lemma92RegisterPlacement_place_update]

theorem place_run {w : ℕ} (ρ : Equiv.Perm ℕ) (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (t : ℕ) (hp : ∀ j< t,let q:=run Q ω c j; FixedPointers ρ q Q[q.pc]?) :
    run (Q.map (placeInstr ρ)) ω (placeConfig ρ c) t=placeConfig ρ (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,run_succ,ih (fun j hj=> hp j (by omega))]
    exact place_step ρ Q ω (run Q ω c t) (hp t (by omega))

end ExactPatternStream.MachineProof
end

/- Stage.PaddingInlineRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof

private theorem lemma92PaddingInlineRAM_pad_frame {w : ℕ} (ω : ℕ → BitVec w) (z : Config w) (t : ℕ) :
    let d := run padFingerprintCode ω z t
    d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      ∀ j, j ∉ lemma92PaddingInlineRAM_padScratch → d.mem j = z.mem j := by
  have once (c : Config w) :
      let d := step padFingerprintCode ω c
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      ∀ j, j ∉ lemma92PaddingInlineRAM_padScratch → d.mem j = c.mem j := by
    cases fetched : padFingerprintCode[c.pc]? with
    | none => simp [step,fetched]
    | some i =>
      have hi := List.mem_of_getElem? fetched
      simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,fetched,Config.assign,Function.update_apply,lemma92PaddingInlineRAM_padScratch] <;>
        first | grind | split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨i,o,k,keep⟩ := once (run padFingerprintCode ω z t)
    exact ⟨i.trans ih.1,o.trans ih.2.1,k.trans ih.2.2.1,
      fun j hj => (keep j hj).trans (ih.2.2.2 j hj)⟩

private theorem lemma92PaddingInlineRAM_pad_fixed {w : ℕ} (ρ : Equiv.Perm ℕ) (q : Config w) :
    FixedPointers ρ q padFingerprintCode[q.pc]? := by
  cases hf : padFingerprintCode[q.pc]? with
  | none => trivial
  | some I =>
    have hI := List.mem_of_getElem? hf
    simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at hI
    rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PaddingInlineRAM_place_inverse {w : ℕ} (ρ : Equiv.Perm ℕ) (z : Config w) :
    placeConfig ρ (placeConfig ρ.symm z) = z := by
  cases z
  simp [placeConfig,Finset.image_image,Function.comp_def]

set_option maxHeartbeats 2500000 in

theorem relocated_padding_digest {w p entry : ℕ} [NeZero p] {Q : Program}
    (ρ : Equiv.Perm ℕ)
    (code : AtBoundary Q (relocatedPaddingKernel ρ) entry (relocatedPaddingKernel ρ).length)
    (ω : ℕ → BitVec w) (z : Config w) (pc : z.pc = entry)
    (a x : ZMod p) (r limit seen : ℕ) (hw : 0 < w) (cap : p*p ≤ 2^w)
    (safeR : 2*r < 2^w) (safeLimit : 2*limit < 2^w) (fit : seen ≤ limit)
    (base : (z.mem (ρ 1)).toNat = a.val) (prime : (z.mem (ρ 3)).toNat = p)
    (digestVal : (z.mem (ρ 4)).toNat = x.val) (remaining : (z.mem (ρ 5)).toNat = r)
    (digestLen : (z.mem (ρ 8)).toNat = seen) (bound : (z.mem (ρ 9)).toNat = limit) :
    ∃ k, let d := run Q ω z k
      d.pc = entry+(relocatedPaddingKernel ρ).length ∧
      (d.mem (ρ 8)).toNat = (readItem a limit (seen,x) (.padding r)).1 ∧
      (d.mem (ρ 4)).toNat = (readItem a limit (seen,x) (.padding r)).2.val ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      (∀ j, j ∉ relocatedPaddingCells ρ → d.mem j = z.mem j) ∧
      ∀ t ≤ k,(run Q ω z t).written ⊆ z.written ∪ relocatedPaddingCells ρ := by
  let z0 := {z with pc := 0}
  let q := placeConfig ρ.symm z0
  have start : placeConfig ρ q = z0 := lemma92PaddingInlineRAM_place_inverse ρ z0
  have addr (j : ℕ) : q.mem j = z.mem (ρ j) := rfl
  obtain ⟨s,exit,len,value⟩ := padding_registers ω q a x r limit seen hw cap safeR safeLimit fit rfl
    (by rw [addr]; exact base) (by rw [addr]; exact prime)
    (by rw [addr]; exact digestVal) (by rw [addr]; exact remaining)
    (by rw [addr]; exact digestLen) (by rw [addr]; exact bound)
  have place (t : ℕ) : run (relocatedPaddingKernel ρ) ω z0 t =
      placeConfig ρ (run padFingerprintCode ω q t) := by
    rw [← start]
    exact place_run ρ padFingerprintCode ω q t (fun j _ => lemma92PaddingInlineRAM_pad_fixed ρ (run padFingerprintCode ω q j))
  have codeLength : (relocatedPaddingKernel ρ).length = 12 := rfl
  have atExit : (run (relocatedPaddingKernel ρ) ω z0 s).pc = (relocatedPaddingKernel ρ).length := by
    rw [place s]
    change (run padFingerprintCode ω q s).pc = _
    exact exit.trans codeLength.symm
  obtain ⟨k,_,done,trace⟩ := inline_to_end code ω z0 (run (relocatedPaddingKernel ρ) ω z0 s) s rfl atExit
  have normalized : atBase entry z0 = z := by cases z; simp_all [z0,atBase]
  rw [normalized,place s] at done
  rw [normalized] at trace
  obtain ⟨inp,out,coins,keep⟩ := lemma92PaddingInlineRAM_pad_frame ω q s
  refine ⟨k,?_⟩
  rw [done]
  refine ⟨?_,?_,?_,inp,out,coins,?_,?_⟩
  · change entry+(run padFingerprintCode ω q s).pc = _
    exact congrArg (entry+·) (exit.trans codeLength.symm)
  · change ((run padFingerprintCode ω q s).mem (ρ.symm (ρ 8))).toNat = _
    simpa only [ρ.symm_apply_apply] using len
  · change ((run padFingerprintCode ω q s).mem (ρ.symm (ρ 4))).toNat = _
    simpa only [ρ.symm_apply_apply] using value
  · intro j hj
    have h : ρ.symm j ∉ lemma92PaddingInlineRAM_padScratch := by
      intro loc
      exact hj (Finset.mem_image.mpr ⟨ρ.symm j,loc,ρ.apply_symm_apply j⟩)
    exact (keep (ρ.symm j) h).trans (by rw [addr,ρ.apply_symm_apply])
  · intro t ht j hj
    rw [trace t ht,place t] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_union.mp (padding_space ω q t hi) with init | added
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp init
      exact Finset.mem_union_left _ (by simpa using hu)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,added,rfl⟩)

theorem reporter_padding_digest {w p entry : ℕ} [NeZero p] {Q : Program}
    (code : AtBoundary Q reporterPaddingKernel entry reporterPaddingKernel.length)
    (ω : ℕ → BitVec w) (z : Config w) (pc : z.pc = entry)
    (a x : ZMod p) (r limit seen : ℕ) (hw : 0 < w) (cap : p*p ≤ 2^w)
    (safeR : 2*r < 2^w) (safeLimit : 2*limit < 2^w) (fit : seen ≤ limit)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (digestVal : (z.mem 18).toNat = x.val) (remaining : (z.mem 29).toNat = r)
    (digestLen : (z.mem 17).toNat = seen) (bound : (z.mem 19).toNat = limit) :
    ∃ k, let d := run Q ω z k
      d.pc = entry+reporterPaddingKernel.length ∧
      (d.mem 17).toNat = (readItem a limit (seen,x) (.padding r)).1 ∧
      (d.mem 18).toNat = (readItem a limit (seen,x) (.padding r)).2.val ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      (∀ j, j ∉ reporterPaddingCells → d.mem j = z.mem j) ∧
      ∀ t ≤ k,(run Q ω z t).written ⊆ z.written ∪ reporterPaddingCells :=
  relocated_padding_digest reporterPaddingRegisters code ω z pc a x r limit seen hw cap
    safeR safeLimit fit base prime digestVal remaining digestLen bound

end ExactPatternStream.OnlineReport
end

/- Stage.DeadlineWords -/
section
namespace ExactPatternStream.MachineProof

theorem append_map_word {α β : Type} (encode : α → β) (P T : List α) (dflt : β)
    (i : Nat) (hi : i < T.length) :
    ((P++T).map encode).getD (P.length+i) dflt = encode T[i] := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

theorem prefix_answer {α : Type} {s t : List α} (earlier : s <+: t) (j : Nat) (a : α)
    (answer : s[j]? = some a) : t[j]? = some a := by
  obtain ⟨tail,rfl⟩ := earlier
  have pos : j < s.length := by
    by_cases h : j < s.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at answer
      cases answer
  rwa [List.getElem?_append_left pos]

end ExactPatternStream.MachineProof
end

/- Stage.FlatLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92FlatLane_unpack_work {b : ℕ} (d : Fin b→Bool) :
    (fun j : Fin b => (List.ofFn d).getD j.val false)=d := by
  funext j
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,j.isLt]

private theorem lemma92FlatLane_packet_map (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem flat_lane {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : ℕ) (d : Fin b→Bool) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish (packLane q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,laneStage,packLane,decode,Prod.mk.eta,lemma92FlatLane_unpack_work,
        fusedRead,List.map_append,lemma92FlatLane_packet_map]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

theorem flat_lane_level {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (first : Bool) (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool))
    (finish : (Fin b→Bool)→Label) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish
      (packLane (triggerStart c first) (c+1) init)) es).2=
      (runLevel u v marker c item first init step finish es).1.map (LevelEvent.mapDone Prod.fst) := by
  rw [flat_lane (bit:=false),fused_level]

end ExactPatternStream.ImplementationProof
end

/- Stage.RawDigestRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92RawDigestRAM_digest_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    let z := regEval rawDigestOps m
    let eq := eqWord (m 17) (m 19)
    z 17 = m 17+(1-eq) ∧
    z 18 = m 18*eq + (((m 18*m 26+m 28) % m 27)*(1-eq)) := by
  simp [regEval,rawDigestOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

theorem raw_digest_block {w p : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (code : ∀ i < rawDigestOps.length,
      Q[z.pc+i]? = rawDigestOps[i]?.map Assignment.instr)
    (a x : ZMod p) (leaf : Leaf) (seen limit : ℕ)
    (lengthOk : seen ≤ limit) (hw : 0 < w) (cap : p*p ≤ 2^w)
    (unit : z.mem 8 = 1) (digestLen : (z.mem 17).toNat = seen)
    (digestVal : (z.mem 18).toNat = x.val) (bound : (z.mem 19).toNat = limit)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (symbol : (z.mem 28).toNat = (fpEnc p leaf).val) :
    let d := run Q ω z rawDigestOps.length
    let q := readItem a limit (seen,x) (.one leaf)
    (d.mem 17).toNat = q.1 ∧ (d.mem 18).toNat = q.2.val ∧
    d.pc = z.pc+rawDigestOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawDigestOps := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω rawDigestOps z code
  obtain ⟨lengthWord,valueWord⟩ := lemma92RawDigestRAM_digest_words z.mem unit
  change regEval rawDigestOps z.mem 17 = _ at lengthWord
  change regEval rawDigestOps z.mem 18 = _ at valueWord
  have equal : (z.mem 17 = z.mem 19) ↔ seen = limit := by
    rw [← digestLen,← bound]
    exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  dsimp only
  refine ⟨?_,?_,pc,inp,out,coin,wr⟩
  · rw [mem,lengthWord,eqWord_correct]
    by_cases short : seen < limit
    · have ne : seen ≠ limit := Nat.ne_of_lt short
      have inWord : limit < 2^w := bound ▸ (z.mem 19).isLt
      have nextFits : seen+1 < 2^w := (Nat.succ_le_of_lt short).trans_lt inWord
      simp [equal,ne,bitWord,readItem,short,BitVec.toNat_add,digestLen,
        BitVec.toNat_one hw,Nat.mod_eq_of_lt nextFits]
    · have eq : seen = limit := by omega
      simp [equal,eq,bitWord,readItem,digestLen]
  · rw [mem,valueWord,eqWord_correct]
    by_cases short : seen < limit
    · have ne : seen ≠ limit := Nat.ne_of_lt short
      simp only [equal,decide_eq_false ne,bitWord,Bool.false_eq_true,if_false,
        readItem,if_pos short,BitVec.ofNat_eq_ofNat,BitVec.mul_zero,
        BitVec.sub_zero,BitVec.mul_one,BitVec.zero_add]
      let s := fpEnc p leaf
      have hx := ZMod.val_lt x
      have ha := ZMod.val_lt a
      have hs := ZMod.val_lt s
      have hmul : x.val*a.val ≤ x.val*p := Nat.mul_le_mul_left _ ha.le
      have hmax : (x.val+1)*p ≤ p*p := Nat.mul_le_mul_right _ (by omega)
      have hsum : x.val*a.val+s.val < 2^w := by nlinarith
      change ((z.mem 18*z.mem 26+z.mem 28) % z.mem 27).toNat = (x*a+s).val
      change (z.mem 28).toNat = s.val at symbol
      rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,digestVal,base,symbol,prime,
        Nat.mod_eq_of_lt (by omega : x.val*a.val < 2^w),Nat.mod_eq_of_lt hsum,
        ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]
    · have eq : seen = limit := by omega
      simp [equal,eq,bitWord,readItem,digestVal]

end ExactPatternStream.MachineProof
end

/- Stage.RawInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem raw_input_block {w p : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ i < rawInputCode.length,Q[c.pc+i]? = rawInputCode[i]?)
    (symbol : ℕ) (tail : List ℕ) (input : c.input = (symbol+1)::tail)
    (unit : c.mem 8 = 1) (fits : symbol+1 < 2^w) (residue : symbol+1 < p) :
    let d := run Q ω c rawInputCode.length
    d.pc = c.pc+3 ∧ d.input = tail ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (d.mem 0).toNat = symbol ∧ (d.mem 28).toNat = (fpEnc p (.sym symbol)).val ∧
    d.mem 7 = 1 ∧ d.written ⊆ c.written ∪ {0,7,28} ∧
    (∀ j, j ∉ ({0,7,28} : Finset ℕ) → d.mem j = c.mem j) := by
  have fetch0 : Q[c.pc]? = some (.read 28) := by
    simpa [rawInputCode] using code 0 (by decide)
  have fetch1 : Q[c.pc+1]? = some (.sub 0 28 8) := code 1 (by decide)
  have fetch2 : Q[c.pc+2]? = some (.bor 7 8 8) := code 2 (by decide)
  have decoded : BitVec.ofNat w (symbol+1) - 1 = BitVec.ofNat w symbol := by
    change BitVec.ofNat w (symbol+1) - BitVec.ofNat w 1 = BitVec.ofNat w symbol
    simpa only [Nat.add_sub_cancel] using
      BitVec.ofNat_sub_ofNat_of_le (w := w) (symbol+1) 1 (by omega) (by omega)
  have value : (fpEnc p (.sym symbol)).val = symbol+1 := by
    change (((symbol+1 : ℕ) : ZMod p)).val = symbol+1
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt residue]
  let r := {c.assign 28 (BitVec.ofNat w (symbol+1)) with input := tail}
  let s := r.assign 0 (BitVec.ofNat w symbol)
  let d := s.assign 7 1
  have step0 : step Q ω c = r := by simp [step,fetch0,input,r]
  have at1 : Q[r.pc]? = some (.sub 0 28 8) := fetch1
  have step1 : step Q ω r = s := by
    rw [step,at1]
    change r.assign 0 _ = s
    have word : r.mem 28 = BitVec.ofNat w (symbol+1) := by simp [r,Config.assign]
    have one : r.mem 8 = 1 := by simp [r,Config.assign,unit]
    rw [word,one,decoded]
  have at2 : Q[s.pc]? = some (.bor 7 8 8) := by
    change Q[(c.pc+1)+1]? = _
    simpa only [Nat.add_assoc] using fetch2
  have step2 : step Q ω s = d := by
    rw [step,at2]
    change s.assign 7 _ = d
    have one : s.mem 8 = 1 := by simp [r,s,Config.assign,unit]
    rw [one,BitVec.or_self]
  dsimp only
  have run3 : run Q ω c rawInputCode.length = d := by
    change run Q ω c (2+1) = d
    rw [run_succ,run_succ,run_succ,run_zero,step0,step1,step2]
  rw [run3]
  have symFits : symbol < 2^w := by omega
  refine ⟨by simp [d,s,r,Config.assign,Nat.add_assoc],rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [d,s,r,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt symFits]
  · simp [d,s,r,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,value]
  · simp [d,s,r,Config.assign]
  · intro i hi
    simp [d,s,r,Config.assign] at hi
    rcases hi with rfl | rfl | rfl | hi
    · simp
    · simp
    · simp
    · exact Finset.mem_union_left _ hi
  · intro j hj
    have outside : j ≠ 7 ∧ j ≠ 0 ∧ j ≠ 28 := by
      simpa [and_comm,and_left_comm] using hj
    simp [d,s,r,Config.assign,Function.update_of_ne,outside.1,outside.2.1,outside.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.RawReportRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem lemma92RawReportRAM_registers_finish {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    regEval rawReportOps m 16 =
      ((eqWord (m 4) (m 3) * m 5) ||| (eqWord (m 4) (m 3+1) * m 6)) *
        (1-eqWord (m 24) (m 19)) * eqWord (m 17) (m 19) * eqWord (m 18) (m 20) := by
  simp [regEval,rawReportOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

private theorem lemma92RawReportRAM_raw_word_mul {w : ℕ} (x y : Bool) :
    bitWord w x * bitWord w y = bitWord w (x && y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92RawReportRAM_raw_word_or {w : ℕ} (x y : Bool) :
    bitWord w x ||| bitWord w y = bitWord w (x || y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92RawReportRAM_word_not {w : ℕ} (x : Bool) :
    1 - bitWord w x = bitWord w (!x) := by
  cases x <;> simp [bitWord]

theorem raw_report_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ i < rawReportOps.length,Q[z.pc+i]? = rawReportOps[i]?.map Assignment.instr)
    (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (symbol : ℕ)
    (fit : r.digest.1 ≤ pat.1) (width : c+1 < 2^w) (hw : 0 < w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (oldLen : (z.mem 24).toNat = r.digest.1)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (newLen : (z.mem 17).toNat = (readItem a pat.1 r.digest (.one (.sym symbol))).1)
    (newVal : (z.mem 18).toNat = (readItem a pat.1 r.digest (.one (.sym symbol))).2.val) :
    let d := run Q ω z rawReportOps.length
    d.mem 16 = bitWord w (bareStep a pat u r (.leaf (.one (.sym symbol)))).hit ∧
    d.pc = z.pc+rawReportOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawReportOps ∧
    (∀ i, i ∉ regCells rawReportOps → d.mem i = z.mem i) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω rawReportOps z code
  let q := readItem a pat.1 r.digest (.one (.sym symbol))
  have eqNat (x y : BitVec w) : x = y ↔ x.toNat = y.toNat := BitVec.toNat_eq
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have succCnt : (z.mem 3+1).toNat = c+1 := by
    rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt width]
  have atCount : (z.mem 4 = z.mem 3) ↔ r.run.1.val = c := by rw [eqNat,runLen,count]
  have atSaturation : (z.mem 4 = z.mem 3+1) ↔ r.run.1.val = c+1 := by rw [eqNat,runLen,succCnt]
  have old : (z.mem 24 = z.mem 19) ↔ r.digest.1 = pat.1 := by rw [eqNat,oldLen,targetLen]
  have len : (z.mem 17 = z.mem 19) ↔ q.1 = pat.1 := by rw [eqNat,newLen,targetLen]
  have value : (z.mem 18 = z.mem 20) ↔ q.2 = pat.2 := by
    rw [eqNat,newVal,targetVal]
    change q.2.val = pat.2.val ↔ q.2 = pat.2
    exact ⟨fun h => ZMod.val_injective p h,congrArg ZMod.val⟩
  have crosses : ((r.digest.1 ≠ pat.1 ∧ q.1 = pat.1) ∧ q.2 = pat.2) ↔
      (r.digest.1 < pat.1 ∧ q = pat) := by
    constructor
    · rintro ⟨⟨neq,hl⟩,hv⟩
      exact ⟨by omega,Prod.ext hl hv⟩
    · rintro ⟨hlt,he⟩
      exact ⟨⟨Nat.ne_of_lt hlt,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  dsimp only
  refine ⟨?_,pc,inp,out,coin,wr,?_⟩
  · rw [mem,lemma92RawReportRAM_registers_finish z.mem unit]
    simp only [eqWord_correct,atCount,atSaturation,old,len,value,boundary,alpha,
      lemma92RawReportRAM_raw_word_mul,lemma92RawReportRAM_raw_word_or,lemma92RawReportRAM_word_not]
    have product : (((!decide (r.digest.1=pat.1)) && decide (q.1=pat.1)) && decide (q.2=pat.2)) =
        decide (r.digest.1< pat.1 ∧ q=pat) := by
      rw [←decide_not,←Bool.decide_and,←Bool.decide_and]
      simp only [crosses]
    simp only [Bool.and_assoc] at product ⊢
    rw [product]
    simp [bareStep,itemRaw,scan_eligibility_cases,q]
  · intro i hi
    rw [mem]
    exact regEval_preserves _ _ _ hi

theorem report_raw_transition {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (symbol : ℕ)
    (code : ∀ i < rawLeafProcessingOps.length,
      Q[z.pc+i]? = rawLeafProcessingOps[i]?.map Assignment.instr)
    (fit : r.digest.1 ≤ pat.1) (runFits : c+1 < 2^w) (hw : 0 < w) (square : p*p ≤ 2^w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1)
    (currentLen : (z.mem 17).toNat = r.digest.1) (currentVal : (z.mem 18).toNat = r.digest.2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (symCode : (z.mem 28).toNat = (fpEnc p (.sym symbol)).val) :
    let d := run Q ω z rawLeafProcessingOps.length
    let next := bareStep a pat u r (.leaf (.one (.sym symbol)))
    d.pc = z.pc+rawLeafProcessingOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawLeafProcessingOps ∧
    d.mem 4 = z.mem 4 ∧ d.mem 5 = z.mem 5 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ regCells rawLeafProcessingOps → d.mem j = z.mem j) := by
  have first : Q[z.pc]? = some (.bor 24 17 17) := by
    rw [←Nat.add_zero z.pc]
    exact code 0 (by decide)
  let mid := z.assign 24 (z.mem 17)
  have start : run Q ω z 1 = mid := by
    rw [run_succ,run_zero]
    simp [step,first,mid]
  have location : mid.pc = z.pc+1 := rfl
  have copy : (mid.mem 24).toNat = r.digest.1 := by
    simpa [mid,Config.assign] using currentLen
  have stay (i : ℕ) (hi : i ≠ 24) : mid.mem i = z.mem i :=
    Function.update_of_ne hi _ _
  have stayNat (i : ℕ) (hi : i ≠ 24) : (mid.mem i).toNat = (z.mem i).toNat :=
    congrArg BitVec.toNat (stay i hi)
  have digestCode : ∀ j < rawDigestOps.length,
      Q[mid.pc+j]? = rawDigestOps[j]?.map Assignment.instr := by
    intro j hj
    have c' := code (1+j) (by
      simp only [rawLeafProcessingOps,List.length_append,List.length_cons]
      omega)
    have fetch : rawLeafProcessingOps[1+j]? = rawDigestOps[j]? := by
      rw [show 1+j=j+1 by omega]
      simp only [rawLeafProcessingOps,List.getElem?_cons_succ,List.getElem?_append_left hj]
    rw [fetch] at c'
    simpa only [location,Nat.add_assoc] using c'
  obtain ⟨dLen,dVal,dPC,dInput,dOut,dCoin,dWrites⟩ :=
    raw_digest_block Q ω mid digestCode a r.digest.2 (.sym symbol) r.digest.1 pat.1 fit hw square
      ((stay 8 (by decide)).trans unit) ((stayNat 17 (by decide)).trans currentLen)
      ((stayNat 18 (by decide)).trans currentVal) ((stayNat 19 (by decide)).trans targetLen)
      ((stayNat 26 (by decide)).trans base) ((stayNat 27 (by decide)).trans prime)
      ((stayNat 28 (by decide)).trans symCode)
  let digest := run Q ω mid rawDigestOps.length
  obtain ⟨_,dmem,_,_,_,_⟩ := reg_circuit Q ω rawDigestOps mid digestCode
  have save (i : ℕ) (hi : i ∉ regCells rawDigestOps) : digest.mem i = mid.mem i := by
    change digest.mem = _ at dmem
    rw [dmem]
    exact regEval_preserves _ _ _ hi
  have saveNat (i : ℕ) (hi : i ∉ regCells rawDigestOps) :
      (digest.mem i).toNat = (mid.mem i).toNat := congrArg BitVec.toNat (save i hi)
  have reportCode : ∀ j < rawReportOps.length,
      Q[digest.pc+j]? = rawReportOps[j]?.map Assignment.instr := by
    intro j hj
    have h := code ((1+rawDigestOps.length)+j) (by
      simp only [rawLeafProcessingOps,List.length_append,List.length_cons]
      omega)
    have fetch : rawLeafProcessingOps[(1+rawDigestOps.length)+j]? = rawReportOps[j]? := by
      rw [show (1+rawDigestOps.length)+j=(rawDigestOps.length+j)+1 by omega]
      simp only [rawLeafProcessingOps,List.getElem?_cons_succ,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rw [fetch] at h
    change digest.pc = mid.pc+rawDigestOps.length at dPC
    simpa only [dPC,location,Nat.add_assoc] using h
  obtain ⟨hit,pc,inp,out,coin,wr,keep⟩ :=
    raw_report_block Q ω digest reportCode a pat u r symbol fit runFits hw
      ((saveNat 3 (by decide)).trans ((stayNat 3 (by decide)).trans count))
      ((saveNat 4 (by decide)).trans ((stayNat 4 (by decide)).trans runLen))
      ((save 5 (by decide)).trans ((stay 5 (by decide)).trans boundary))
      ((save 6 (by decide)).trans ((stay 6 (by decide)).trans alpha))
      ((save 8 (by decide)).trans ((stay 8 (by decide)).trans unit))
      ((saveNat 24 (by decide)).trans copy)
      ((saveNat 19 (by decide)).trans ((stayNat 19 (by decide)).trans targetLen))
      ((saveNat 20 (by decide)).trans ((stayNat 20 (by decide)).trans targetVal))
      dLen dVal
  have length : rawLeafProcessingOps.length = (1+rawDigestOps.length)+rawReportOps.length := rfl
  have cells : regCells rawLeafProcessingOps = insert 24 (regCells rawDigestOps ∪ regCells rawReportOps) := by decide
  dsimp only
  rw [length,run_add,run_add,start]
  refine ⟨pc.trans ?_,inp.trans (dInput.trans rfl),out.trans (dOut.trans rfl),coin.trans (dCoin.trans rfl),?_,
    (keep 4 (by decide)).trans ((save 4 (by decide)).trans (stay 4 (by decide))),
    (keep 5 (by decide)).trans ((save 5 (by decide)).trans (stay 5 (by decide))),?_,?_,hit,?_⟩
  · rw [show digest.pc = mid.pc+rawDigestOps.length from dPC,location]
    omega
  · rw [wr,show digest.written = mid.written ∪ regCells rawDigestOps from dWrites,cells]
    simp [mid,Config.assign,Finset.insert_union,Finset.union_insert,Finset.union_assoc]
  · rw [keep 17 (by decide)]
    exact dLen
  · rw [keep 18 (by decide)]
    exact dVal
  · intro j hj
    have notSet : j ≠ 24 ∧ j ∉ regCells rawDigestOps ∧ j ∉ regCells rawReportOps := by
      simpa only [cells,Finset.mem_insert,Finset.mem_union,not_or] using hj
    exact (keep j notSet.2.2).trans ((save j notSet.2.1).trans (stay j notSet.1))

theorem text_leaf_input_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (symbol : ℕ) (tail : List ℕ)
    (code : ∀ i < textLeafInputCode.length,Q[z.pc+i]? = textLeafInputCode[i]?)
    (input : z.input = (symbol+1)::tail) (symbolFits : symbol+1 < 2^w) (residue : symbol+1 < p)
    (fit : r.digest.1 ≤ pat.1) (runFits : c+1 < 2^w) (hw : 0 < w) (square : p*p ≤ 2^w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1)
    (currentLen : (z.mem 17).toNat = r.digest.1) (currentVal : (z.mem 18).toNat = r.digest.2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p) :
    let d := run Q ω z textLeafInputCode.length
    let next := bareStep a pat u r (.leaf (.one (.sym symbol)))
    d.pc = z.pc+textLeafInputCode.length ∧ d.input = tail ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written ⊆ z.written ∪ ({0,7,28} ∪ regCells rawLeafProcessingOps) ∧
    (d.mem 0).toNat = symbol ∧ d.mem 7 = bitWord w (alphaOf (.raw symbol)) ∧
    d.mem 4 = z.mem 4 ∧ d.mem 5 = z.mem 5 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ ({0,7,28} ∪ regCells rawLeafProcessingOps : Finset ℕ) → d.mem j = z.mem j) := by
  let mid := run Q ω z rawInputCode.length
  have inputCode : ∀ i < rawInputCode.length,Q[z.pc+i]? = rawInputCode[i]? := by
    intro i hi
    have h := code i (by simp only [textLeafInputCode,List.length_append,List.length_map]; omega)
    rwa [textLeafInputCode,List.getElem?_append_left hi] at h
  obtain ⟨pc,inp,out,coin,raw,fp,incoming,writes,keeps⟩ :=
    raw_input_block (p := p) Q ω z inputCode symbol tail input unit symbolFits residue
  have location : mid.pc = z.pc+rawInputCode.length := pc
  have rawCode : ∀ i < rawLeafProcessingOps.length,
      Q[mid.pc+i]? = rawLeafProcessingOps[i]?.map Assignment.instr := by
    intro i hi
    have h := code (rawInputCode.length+i) (by
      simp only [textLeafInputCode,List.length_append,List.length_map]
      omega)
    rw [textLeafInputCode,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_map] at h
    simpa only [location,Nat.add_assoc] using h
  have keepNat (j : ℕ) (hj : j ∉ ({0,7,28} : Finset ℕ)) :
      (mid.mem j).toNat = (z.mem j).toNat := congrArg BitVec.toNat (keeps j hj)
  obtain ⟨loc,inp',out',coin',writes',runLen',boundary',len',value',hit',keeps'⟩ :=
    report_raw_transition Q ω mid a pat u r symbol rawCode fit runFits hw square
      ((keepNat 3 (by decide)).trans count) ((keepNat 4 (by decide)).trans runLen)
      ((keeps 5 (by decide)).trans boundary) ((keeps 6 (by decide)).trans alpha)
      ((keeps 8 (by decide)).trans unit)
      ((keepNat 17 (by decide)).trans currentLen) ((keepNat 18 (by decide)).trans currentVal)
      ((keepNat 19 (by decide)).trans targetLen) ((keepNat 20 (by decide)).trans targetVal)
      ((keepNat 26 (by decide)).trans base) ((keepNat 27 (by decide)).trans prime) fp
  dsimp only
  rw [textLeafInputCode,List.length_append,List.length_map,run_add]
  refine ⟨loc.trans (by rw [location,Nat.add_assoc]),inp'.trans inp,out'.trans out,coin'.trans coin,?_,
    (congrArg BitVec.toNat (keeps' 0 (by decide))).trans raw,
    (keeps' 7 (by decide)).trans incoming,
    runLen'.trans (keeps 4 (by decide)),boundary'.trans (keeps 5 (by decide)),len',value',hit',?_⟩
  · rw [writes',←Finset.union_assoc]
    exact Finset.union_subset_union writes Finset.Subset.rfl
  · intro j hj
    have outside : j ∉ ({0,7,28} : Finset ℕ) ∧ j ∉ regCells rawLeafProcessingOps := by
      simpa only [Finset.mem_union,not_or] using hj
    exact (keeps' j outside.2).trans (keeps j outside.1)

end ExactPatternStream.MachineProof
end

/- Stage.ReportClockRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reporter_emit_update {w base ret : ℕ} {Q : Program}
    (code : ∀ i < 6,Q[base+i]? = (reporterEmitCode base ret)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=base) (unit : (c.mem 8).toNat=1)
    (rem : ℕ) (count : (c.mem 32).toNat=rem) (safe : 2*max rem 1 < 2^w) :
    let d := run Q ω c 4
    d.pc=ret ∧ d.input=c.input ∧ d.coinPos=c.coinPos ∧
    (d.mem 32).toNat=rem-1 ∧
    d.output=c.output++(if rem=0 then [(c.mem 16).toNat] else []) ∧
    (∀ j,j≠32 → j≠33 → d.mem j=c.mem j) ∧
    d.written ⊆ insert 32 (insert 33 c.written) := by
  have a : Q[base]?=some (.sub 33 32 8) := by simpa [reporterEmitCode] using code 0 (by decide)
  have b : Q[base+1]?=some (.bltz 33 (base+4)) := code 1 (by decide)
  have e : Q[base+2]?=some (.sub 32 32 8) := code 2 (by decide)
  have f : Q[base+3]?=some (.jmp ret) := code 3 (by decide)
  have g : Q[base+4]?=some (.write 16) := code 4 (by decide)
  have h : Q[base+5]?=some (.jmp ret) := code 5 (by decide)
  have sign : (c.mem 32-c.mem 8).msb=decide (rem=0) := by
    rw [signed_compare _ _ (by omega) (by omega),count,unit]
    simp
  dsimp only
  by_cases zero : rem=0
  · simp [run,Function.iterate_succ_apply',step,pc,a,b,g,h,Config.assign,Function.update_apply,
      sign,zero,count,Nat.add_assoc,Finset.subset_insert] <;> grind
  · have val : (c.mem 32-c.mem 8).toNat=rem-1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),count,unit]
    simp [run,Function.iterate_succ_apply',step,pc,a,b,e,f,Config.assign,Function.update_apply,
      sign,zero,val,Nat.add_assoc] <;> grind

theorem reporter_stream_return {w σ base ret readReg : ℕ} {Q : Program}
    (code : ∀ i < 6,Q[base+i]? = (reporterEmitCode base ret)[i]?)
    (readAt : Q[ret]?=some (.read readReg))
    (P T : List (Fin σ)) (ω : ℕ → BitVec w) (j : ℕ) (old c : Config w)
    (prev : streamState Q P T ω j=some old)
    (reach : Reach Q ω (feed old [(streamWords P T).getD j 0]) c)
    (pc : c.pc=base) (empty : c.input=[]) (unit : (c.mem 8).toNat=1)
    (count : (c.mem 32).toNat=2*P.length-1-j) (safe : 4*P.length<2^w)
    (hm : 1 ≤ P.length) (before : c.output.length=j+1-2*P.length) :
    let d := run Q ω c 4
    streamState Q P T ω (j+1)=some d ∧ (d.mem 32).toNat=2*P.length-1-(j+1) ∧
    d.output.length=j+2-2*P.length ∧
    (2*P.length ≤ j+1 → d.output[j+1-2*P.length]?=some (c.mem 16).toNat) ∧
    (∀ r,r≠32 → r≠33 → d.mem r=c.mem r) ∧
    d.written⊆insert 32 (insert 33 c.written) := by
  have cap : 2*max (2*P.length-1-j) 1 < 2^w := by
    have bound : max (2*P.length-1-j) 1 ≤ 2*P.length := by omega
    omega
  obtain ⟨loc,inp,_,next,out,keeps,charge⟩ := reporter_emit_update code ω c pc unit _ count cap
  let d := run Q ω c 4
  have finished : IsCompleted Q d := ⟨⟨readReg,loc.symm ▸ readAt⟩,inp.trans empty⟩
  have runs : Reach Q ω (feed old [(streamWords P T).getD j 0]) d := reach.trans ⟨4,rfl⟩
  have done := (complete_iff Q ω _ _).mpr ⟨finished,runs⟩
  dsimp only
  rw [streamState,prev,Option.bind_some,done]
  refine ⟨rfl,next.trans (by omega),?_,?_,keeps,charge⟩
  · rw [out,List.length_append,before]
    split <;> simp <;> omega
  · intro due
    rw [out,if_pos (by omega),←before]
    simp

end ExactPatternStream.MachineProof
end

/- Stage.PaddingReportRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem lemma92PaddingReportRAM_pad_finish_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    regEval paddingFinishOps m 16 = m 16 |||
      (((eqWord (m 4) (m 3) * m 5) ||| (eqWord (m 4) (m 3+1) * m 6)) *
        (1-eqWord (m 24) (m 19)) * eqWord (m 17) (m 19) * eqWord (m 18) (m 20)) := by
  let cmp := fun x y : BitVec w => m 8 - ((x ^^^ y) / (x ^^^ y))
  have eq : regEval paddingFinishOps m 16 = m 16 |||
      (((cmp (m 4) (m 3) * m 5) ||| (cmp (m 4) (m 3+m 8) * m 6)) *
        (m 8-cmp (m 24) (m 19)) * cmp (m 17) (m 19) * cmp (m 18) (m 20)) := rfl
  simpa only [cmp,unit,eqWord] using eq

private theorem lemma92PaddingReportRAM_pad_word_mul {w : ℕ} (x y : Bool) :
    bitWord w x * bitWord w y = bitWord w (x && y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92PaddingReportRAM_pad_word_or {w : ℕ} (x y : Bool) :
    bitWord w x ||| bitWord w y = bitWord w (x || y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92PaddingReportRAM_pad_word_not {w : ℕ} (x : Bool) :
    1 - bitWord w x = bitWord w (!x) := by
  cases x <;> simp [bitWord]

set_option maxHeartbeats 1500000 in

theorem padding_finish_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (n : ℕ)
    (code : ∀ i < paddingFinishOps.length,Q[z.pc+i]? = paddingFinishOps[i]?.map Assignment.instr)
    (hw : 0 < w) (countFits : c+1 < 2^w) (fit : r.digest.1 ≤ pat.1)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (flag : z.mem 16 = bitWord w r.hit)
    (oldLen : (z.mem 24).toNat = r.digest.1)
    (newLen : (z.mem 17).toNat = (readItem a pat.1 r.digest (.padding n)).1)
    (newVal : (z.mem 18).toNat = (readItem a pat.1 r.digest (.padding n)).2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val) :
    let d := run Q ω z paddingFinishOps.length
    d.mem 16 = bitWord w (bareStep a pat u r (.leaf (.padding n))).hit ∧
    d.pc = z.pc+paddingFinishOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells paddingFinishOps ∧
    (∀ j, j ∉ regCells paddingFinishOps → d.mem j = z.mem j) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω paddingFinishOps z code
  let q := readItem a pat.1 r.digest (.padding n)
  have same (x y : BitVec w) : x = y ↔ x.toNat = y.toNat := BitVec.toNat_eq
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have plus : (z.mem 3+1).toNat = c+1 := by
    rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt countFits]
  have eqc : z.mem 4 = z.mem 3 ↔ r.run.1.val = c := by rw [same,runLen,count]
  have eqs : z.mem 4 = z.mem 3+1 ↔ r.run.1.val = c+1 := by rw [same,runLen,plus]
  have eold : z.mem 24 = z.mem 19 ↔ r.digest.1 = pat.1 := by rw [same,oldLen,targetLen]
  have elen : z.mem 17 = z.mem 19 ↔ q.1 = pat.1 := by rw [same,newLen,targetLen]
  have eval : z.mem 18 = z.mem 20 ↔ q.2 = pat.2 := by
    rw [same,newVal,targetVal]
    change q.2.val = pat.2.val ↔ q.2 = pat.2
    exact ⟨fun h => ZMod.val_injective p h,congrArg ZMod.val⟩
  have crosses : ((r.digest.1 ≠ pat.1 ∧ q.1 = pat.1) ∧ q.2 = pat.2) ↔
      (r.digest.1 < pat.1 ∧ q = pat) := by
    constructor
    · rintro ⟨⟨neq,l⟩,v⟩
      exact ⟨by omega,Prod.ext l v⟩
    · rintro ⟨lt,h⟩
      exact ⟨⟨lt.ne,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩
  dsimp only
  refine ⟨?_,pc,inp,out,coin,wr,fun j hj => by rw [mem]; exact regEval_preserves _ _ j hj⟩
  rw [mem,lemma92PaddingReportRAM_pad_finish_words z.mem unit]
  simp only [eqWord_correct,eqc,eqs,eold,elen,eval,flag,boundary,alpha,lemma92PaddingReportRAM_pad_word_not,
    lemma92PaddingReportRAM_pad_word_mul,lemma92PaddingReportRAM_pad_word_or]
  have crossBit : ((!decide (r.digest.1=pat.1) && decide (q.1=pat.1)) && decide (q.2=pat.2)) =
      decide (r.digest.1< pat.1 ∧ q=pat) := by
    rw [←decide_not,←Bool.decide_and,←Bool.decide_and]
    simp only [crosses]
  simp only [Bool.and_assoc] at crossBit ⊢
  rw [crossBit]
  simp [bareStep,itemRaw,scan_eligibility_cases,q]

set_option maxHeartbeats 3000000 in

theorem report_padding_transition {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (n : ℕ)
    (code : ∀ i < (reporterPaddingCode z.pc).length,Q[z.pc+i]? = (reporterPaddingCode z.pc)[i]?)
    (hw : 0 < w) (countFits : c+1 < 2^w) (cap : p*p ≤ 2^w)
    (safeN : 2*n < 2^w) (safePat : 2*pat.1 < 2^w) (fit : r.digest.1 ≤ pat.1)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (flag : z.mem 16 = bitWord w r.hit)
    (digestLen : (z.mem 17).toNat = r.digest.1) (digestVal : (z.mem 18).toNat = r.digest.2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (remaining : (z.mem 29).toNat = n) :
    ∃ k, let d := run Q ω z k
      let next := bareStep a pat u r (.leaf (.padding n))
      d.pc = z.pc+(reporterPaddingCode z.pc).length ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.mem 16 = bitWord w next.hit ∧ (d.mem 17).toNat = next.digest.1 ∧
      (d.mem 18).toNat = next.digest.2.val ∧
      (∀ j, j ∉ reporterPaddingFootprint → d.mem j = z.mem j) ∧
      ∀ t ≤ k,(run Q ω z t).written ⊆ z.written ∪ reporterPaddingFootprint := by
  have atSave : Q[z.pc]? = some (.bor 24 17 17) := by
    rw [← Nat.add_zero z.pc]
    exact code 0 (by simp [reporterPaddingCode])
  let s := z.assign 24 (z.mem 17)
  have saved : run Q ω z 1 = s := by
    rw [run_succ,run_zero]
    simp [step,atSave,s]
  have sPc : s.pc = z.pc+1 := rfl
  have sKeep (j : ℕ) (hj : j ≠ 24) : s.mem j = z.mem j := Function.update_of_ne hj _ _
  have sNat (j : ℕ) (hj : j ≠ 24) : (s.mem j).toNat = (z.mem j).toNat :=
    congrArg BitVec.toNat (sKeep j hj)
  have sOld : (s.mem 24).toNat = r.digest.1 := by
    simpa [s,Config.assign] using digestLen
  have length : (reporterPaddingCode z.pc).length =
      1+reporterPaddingKernel.length+paddingFinishOps.length := by
    simp [reporterPaddingCode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have digestCode : AtBoundary Q reporterPaddingKernel s.pc reporterPaddingKernel.length := by
    intro i hi
    have here := code (1+i) (by rw [length]; omega)
    rw [show 1+i=i+1 by omega,reporterPaddingCode,List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using hi),List.getElem?_map] at here
    simpa only [sPc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using here
  obtain ⟨t,exit,dLen,dVal,dInput,dOutput,dCoin,dKeep,dSpace⟩ := reporter_padding_digest
    digestCode ω s rfl a r.digest.2 n pat.1 r.digest.1 hw cap safeN safePat fit
    ((sNat 26 (by decide)).trans base) ((sNat 27 (by decide)).trans prime)
    ((sNat 18 (by decide)).trans digestVal) ((sNat 29 (by decide)).trans remaining)
    ((sNat 17 (by decide)).trans digestLen) ((sNat 19 (by decide)).trans targetLen)
  let d := run Q ω s t
  change d.pc = _ at exit
  have stable (j : ℕ) (hj : j ∉ reporterPaddingCells) (hj' : j ≠ 24) : d.mem j = z.mem j :=
    (dKeep j hj).trans (sKeep j hj')
  have stableNat (j : ℕ) (hj : j ∉ reporterPaddingCells) (hj' : j ≠ 24) :
      (d.mem j).toNat = (z.mem j).toNat := congrArg BitVec.toNat (stable j hj hj')
  have finishCode : ∀ i < paddingFinishOps.length,
      Q[d.pc+i]? = paddingFinishOps[i]?.map Assignment.instr := by
    intro i hi
    have here := code (1+reporterPaddingKernel.length+i) (by rw [length]; omega)
    rw [show 1+reporterPaddingKernel.length+i=(reporterPaddingKernel.length+i)+1 by omega,
      reporterPaddingCode,List.getElem?_cons_succ,
      List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
      List.getElem?_map] at here
    simpa only [exit,sPc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using here
  obtain ⟨hit,finalPc,inp,out,coins,wr,keep⟩ := padding_finish_block Q ω d a pat u r n finishCode
    hw countFits fit ((stableNat 3 (by decide) (by decide)).trans count)
    ((stableNat 4 (by decide) (by decide)).trans runLen)
    ((stable 5 (by decide) (by decide)).trans boundary)
    ((stable 6 (by decide) (by decide)).trans alpha)
    ((stable 8 (by decide) (by decide)).trans unit)
    ((stable 16 (by decide) (by decide)).trans flag)
    ((congrArg BitVec.toNat (dKeep 24 (by decide))).trans sOld) dLen dVal
    ((stableNat 19 (by decide) (by decide)).trans targetLen)
    ((stableNat 20 (by decide) (by decide)).trans targetVal)
  let k := 1+t+paddingFinishOps.length
  have final : run Q ω z k = run Q ω d paddingFinishOps.length := by
    dsimp only [k,d]
    rw [run_add,run_add,saved]
  have writes : (run Q ω z k).written ⊆ z.written ∪ reporterPaddingFootprint := by
    rw [final,wr]
    intro j hj
    rcases Finset.mem_union.mp hj with old | scratch
    · rcases Finset.mem_union.mp (dSpace t le_rfl old) with earlier | pad
      · rcases Finset.mem_insert.mp earlier with temp | old
        · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl temp))
        · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ pad))
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ scratch))
  refine ⟨k,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun j hj => (PackedRAM.run_written_mono Q ω z hj).trans writes⟩
  · rw [final,finalPc,exit,sPc,length] <;> omega
  · rw [final,inp,dInput] <;> rfl
  · rw [final,out,dOutput] <;> rfl
  · rw [final,coins,dCoin] <;> rfl
  · rw [final]
    exact hit
  · rw [final,keep 17 (by decide)]
    exact dLen
  · rw [final,keep 18 (by decide)]
    exact dVal
  · intro j hj
    have hn : j ≠ 24 ∧ j ∉ reporterPaddingCells ∧ j ∉ regCells paddingFinishOps := by
      simpa only [reporterPaddingFootprint,Finset.mem_insert,Finset.mem_union,not_or] using hj
    rw [final,keep j hn.2.2]
    exact stable j hn.2.1 hn.1

end ExactPatternStream.MachineProof
end

/- Stage.ReporterInvariant -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem ReporterParameters.congrOn {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {src dst : ℕ → BitVec w} (h : ReporterParameters c a pat u src)
    (safe : ∀ j ∈ reporterParameterCells,dst j = src j) : ReporterParameters c a pat u dst :=
  ⟨(safe 3 (by decide)).trans h.count,(safe 6 (by decide)).trans h.alpha,
    (safe 8 (by decide)).trans h.unit,
    (congrArg BitVec.toNat (safe 19 (by decide))).trans h.targetSize,
    (congrArg BitVec.toNat (safe 20 (by decide))).trans h.targetValue,
    (congrArg BitVec.toNat (safe 26 (by decide))).trans h.base,
    (congrArg BitVec.toNat (safe 27 (by decide))).trans h.prime⟩

theorem ReporterMemory.congrOn {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {src dst : ℕ → BitVec w}
    (h : ReporterMemory a pat u r src) (same : ∀ j ∈ reporterStateCells,dst j = src j) :
    ReporterMemory a pat u r dst :=
  ⟨h.parameters.congrOn (fun j hj => same j (Finset.mem_union_left _ hj)),
    (same 4 (by decide)).trans h.runSize,(same 5 (by decide)).trans h.boundary,
    (same 16 (by decide)).trans h.hit,
    (congrArg BitVec.toNat (same 17 (by decide))).trans h.digestSize,
    (congrArg BitVec.toNat (same 18 (by decide))).trans h.digestValue,h.clipped⟩

private theorem ReporterMemory.countValue {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {mem : ℕ → BitVec w} (h : ReporterMemory a pat u r mem)
    (fit : c+1 < 2^w) : (mem 3).toNat = c := by
  rw [h.parameters.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem ReporterMemory.runValue {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {mem : ℕ → BitVec w} (h : ReporterMemory a pat u r mem)
    (fit : c+1 < 2^w) : (mem 4).toNat = r.run.1.val := by
  have bound := r.run.1.isLt
  rw [h.runSize,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 2000000 in
theorem text_leaf_refines_reporter {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (symbol : ℕ) (tail : List ℕ)
    (code : ∀ i < textLeafInputCode.length,Q[z.pc+i]? = textLeafInputCode[i]?)
    (input : z.input = (symbol+1)::tail) (symFit : symbol+1 < 2^w) (residue : symbol+1 < p)
    (hw : 0 < w) (countFits : c+1 < 2^w) (square : p*p ≤ 2^w)
    (h : ReporterMemory a pat u r z.mem) :
    let d := run Q ω z textLeafInputCode.length
    ReporterResult z d (z.pc+textLeafInputCode.length) tail textLeafCells a pat u
      (bareStep a pat u r (.leaf (.one (.sym symbol)))) ∧
      (d.mem 0).toNat = symbol ∧ d.mem 7 = bitWord w (alphaOf (.raw symbol)) := by
  obtain ⟨pc,inp,out,coins,space,sym,incoming,runLen,bound,len,val,hit,keep⟩ :=
    text_leaf_input_block Q ω z a pat u r symbol tail code input symFit residue h.clipped countFits hw square
      (h.countValue countFits) (h.runValue countFits) h.boundary h.parameters.alpha h.parameters.unit
      h.digestSize h.digestValue h.parameters.targetSize h.parameters.targetValue h.parameters.base h.parameters.prime
  have params := h.parameters.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells textLeafCells)) hj))
  exact ⟨⟨pc,inp,out,coins,space,keep,⟨params,runLen.trans h.runSize,bound.trans h.boundary,
    hit,len,val,bare_digest_le a pat u r _ h.clipped⟩⟩,sym,incoming⟩

set_option maxHeartbeats 2000000 in
theorem padding_refines_reporter {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (n : ℕ)
    (code : ∀ i < (reporterPaddingCode z.pc).length,Q[z.pc+i]? = (reporterPaddingCode z.pc)[i]?)
    (hw : 0 < w) (countFits : c+1 < 2^w) (cap : p*p ≤ 2^w)
    (safeN : 2*n < 2^w) (safePat : 2*pat.1 < 2^w)
    (remaining : (z.mem 29).toNat = n) (h : ReporterMemory a pat u r z.mem) :
    ∃ t, ReporterResult z (run Q ω z t) (z.pc+(reporterPaddingCode z.pc).length) z.input
      reporterPaddingFootprint a pat u (bareStep a pat u r (.leaf (.padding n))) := by
  obtain ⟨t,pc,inp,out,coins,hit,len,val,keep,space⟩ := report_padding_transition Q ω z a pat u r n code
    hw countFits cap safeN safePat h.clipped (h.countValue countFits) (h.runValue countFits)
    h.boundary h.parameters.alpha h.parameters.unit h.hit h.digestSize h.digestValue
    h.parameters.targetSize h.parameters.targetValue h.parameters.base h.parameters.prime remaining
  have params := h.parameters.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells reporterPaddingFootprint)) hj))
  exact ⟨t,pc,inp,out,coins,space t le_rfl,keep,⟨params,(keep 4 (by decide)).trans h.runSize,
    (keep 5 (by decide)).trans h.boundary,hit,len,val,bare_digest_le a pat u r _ h.clipped⟩⟩

set_option maxHeartbeats 2000000 in
theorem done_refines_reporter {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u x : Label) (r : BareLatch p c)
    (code : ∀ i < (triggerOps ++ doneReportOps).length,
      Q[z.pc+i]? = ((triggerOps ++ doneReportOps)[i]?).map Assignment.instr)
    (equal : z.mem 0 = z.mem 1 ↔ x = u) (copy : z.mem 2 = z.mem 1)
    (incoming : z.mem 7 = bitWord w (alphaOf x)) (hw : 0 < w) (countFits : c+1 < 2^w)
    (h : ReporterMemory a pat u r z.mem) :
    ReporterResult z (run Q ω z (triggerOps ++ doneReportOps).length)
      (z.pc+(triggerOps ++ doneReportOps).length) z.input reporterDoneCells a pat u
      (bareStep a pat u r (.done x)) := by
  obtain ⟨pc,inp,out,coins,space,runLen,bound,len,val,hit,keep⟩ := report_done_transition Q ω z pat a r u x code
    equal copy h.parameters.count h.runSize h.boundary h.parameters.alpha incoming h.parameters.unit
    h.hit h.parameters.targetSize h.parameters.targetValue hw countFits
  have params := h.parameters.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells reporterDoneCells)) hj))
  refine ⟨pc,inp,out,coins,?_,keep,⟨params,runLen,bound,hit,len,val,bare_digest_le a pat u r _ h.clipped⟩⟩
  rw [space]
  exact Finset.Subset.refl _

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TextPassPacket_pad_digest_add {p : ℕ} (a : ZMod p) (limit : ℕ)
    (q : ℕ × ZMod p) (m n : ℕ) :
    readItem a limit (readItem a limit q (.padding m)) (.padding n) =
      readItem a limit q (.padding (m+n)) := by
  let i := min m (limit-q.1)
  let j := min n (limit-(q.1+i))
  have total : i+j=min (m+n) (limit-q.1) := by dsimp [i,j]; omega
  change (q.1+i+j, q.2*a^i*a^j) = (q.1+min (m+n) (limit-q.1), q.2*a^min (m+n) (limit-q.1))
  rw [Nat.add_assoc,mul_assoc,←pow_add,total]

private theorem lemma92TextPassPacket_pad_zero {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) : lemma92TextPassPacket_pad a pat u r 0 = r := by
  cases r with
  | mk run d hit =>
    have h : ¬(d.1< pat.1 ∧ d=pat) := by rintro ⟨lt,rfl⟩; omega
    simp [lemma92TextPassPacket_pad,bareStep,readItem,itemRaw,h]

private theorem lemma92TextPassPacket_pad_add {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (m n : ℕ) :
    lemma92TextPassPacket_pad a pat u (lemma92TextPassPacket_pad a pat u r m) n = lemma92TextPassPacket_pad a pat u r (m+n) := by
  let q := r.digest
  let d := readItem a pat.1 q (.padding m)
  let e := readItem a pat.1 d (.padding n)
  have joined : e = readItem a pat.1 q (.padding (m+n)) := lemma92TextPassPacket_pad_digest_add a _ _ _ _
  have mono : q.1 ≤ d.1 := Nat.le_add_right .. 
  change (⟨r.run,e,((r.hit && true || startScan u c r.run && decide (q.1< pat.1 ∧ d=pat)) && true ||
    startScan u c r.run && decide (d.1< pat.1 ∧ e=pat))⟩ : BareLatch p c) = _
  change _ = (⟨r.run,readItem a pat.1 q (.padding (m+n)),r.hit && true || startScan u c r.run &&
    decide (q.1< pat.1 ∧ readItem a pat.1 q (.padding (m+n))=pat)⟩ : BareLatch p c)
  rw [←joined]
  by_cases short : d.1< pat.1
  · have early : d≠pat := by rintro eq; rw [eq] at short; omega
    simp [short,early,mono.trans_lt short]
  · have frozen : e=d := by
      have room : pat.1-d.1=0 := by omega
      simp [e,readItem,room]
    simp [short,frozen]

private theorem lemma92TextPassPacket_pad_clamp {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (n : ℕ) :
    lemma92TextPassPacket_pad a pat u r (min pat.1 n) = lemma92TextPassPacket_pad a pat u r n := by
  have cap : min (min pat.1 n) (pat.1-r.digest.1) = min n (pat.1-r.digest.1) := by omega
  simp [lemma92TextPassPacket_pad,bareStep,readItem,itemRaw,cap]
  rw [←Bool.decide_and]
  congr 3 <;> apply Subsingleton.elim

private theorem lemma92TextPassPacket_pad_repeat {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (width n : ℕ) :
    repeatLeaves (bareStep a pat u) (.padding width) n r = lemma92TextPassPacket_pad a pat u r (n*width) := by
  induction n generalizing r with
  | zero => simp [repeatLeaves,lemma92TextPassPacket_pad_zero]
  | succ n ih =>
    change repeatLeaves _ _ n (lemma92TextPassPacket_pad a pat u r width) = _
    rw [ih,lemma92TextPassPacket_pad_add,Nat.succ_mul,Nat.add_comm]

theorem text_packet_sweep {S : Type} {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p)
    (u : Label) (fs : List (FlatStage LeafItem S)) (rows : PaddingRows fs)
    (x : Option Label) (total : ℕ) (r : BareLatch p c) :
    let packet := textPacket pat.1 fs x total
    sweep (bareStep a pat u) fs x (bareStep a pat u r (.leaf (.padding total))) =
      (packet.1,finishTextPacket a pat u r packet.2.1 packet.2.2) := by
  induction fs generalizing x total with
  | nil => cases x <;> rfl
  | cons f fs ih =>
    cases x with
    | none => rfl
    | some x =>
      let z := f.update f.state x
      let amt := min pat.1 (total+z.2.1*padWidth f.item)
      have tail : PaddingRows fs := fun g hg => rows g (List.mem_cons_of_mem _ hg)
      have updates : repeatLeaves (bareStep a pat u) f.item z.2.1 (lemma92TextPassPacket_pad a pat u r total) =
          lemma92TextPassPacket_pad a pat u r amt := by
        calc
          _ = repeatLeaves (bareStep a pat u) (.padding (padWidth f.item)) z.2.1
              (lemma92TextPassPacket_pad a pat u r total) := congrArg (fun item => repeatLeaves _ item _ _)
                (rows f List.mem_cons_self)
          _ = _ := (lemma92TextPassPacket_pad_repeat a pat u _ _ _).trans ((lemma92TextPassPacket_pad_add a pat u r _ _).trans
            (lemma92TextPassPacket_pad_clamp a pat u r _).symm)
      have rest :=  ih tail z.2.2 amt
      change ({f with state:=z.1}::(sweep _ fs z.2.2 _).1,(sweep _ fs z.2.2 _).2) =
        ({f with state:=z.1}::(textPacket pat.1 fs z.2.2 amt).1, _)
      change sweep _ fs z.2.2 (lemma92TextPassPacket_pad a pat u r amt) = _ at rest
      rw [show bareStep a pat u r (.leaf (.padding total))=lemma92TextPassPacket_pad a pat u r total from rfl,updates,rest]
      rfl

theorem text_packet_rows {S : Type} (limit : ℕ) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (x : Option Label) (total : ℕ) :
    PaddingRows (textPacket limit fs x total).1 := by
  induction fs generalizing x total with
  | nil => cases x <;> exact rows
  | cons f fs ih =>
    cases x with
    | none => exact rows
    | some x =>
      let z := f.update f.state x
      let amt := min limit (total+z.2.1*padWidth f.item)
      intro g hg
      change g∈{f with state:=z.1}::(textPacket limit fs z.2.2 amt).1 at hg
      rcases List.mem_cons.mp hg with first | later
      · subst g; exact rows f List.mem_cons_self
      · exact ih (fun v hv => rows v (List.mem_cons_of_mem _ hv)) z.2.2 amt g later

theorem text_packet_fits {S : Type} (limit : ℕ) (fs : List (FlatStage LeafItem S))
    (x : Option Label) (total : ℕ) (bound : total≤ limit) :
    (textPacket limit fs x total).2.1≤ limit := by
  induction fs generalizing x total with
  | nil => cases x <;> exact bound
  | cons f fs ih =>
    cases x with
    | none => exact bound
    | some x => exact ih _ _ (Nat.min_le_left ..)

theorem packet_text_fold {σ p c : ℕ} {S : Type} (a : ZMod p) (pat : ℕ × ZMod p)
    (u : Label) (xs : List (Fin σ)) (fs : List (FlatStage LeafItem S)) (rows : PaddingRows fs)
    (r : BareLatch p c) :
    xs.foldl (packetTextTick a pat u) (fs,r) =
      xs.foldl (fun q x => sweep (bareStep a pat u) q.1 (some (.raw x.val))
        (bareStep a pat u q.2 (.leaf (.one (.sym x.val))))) (fs,r) := by
  induction xs generalizing fs r with
  | nil => rfl
  | cons x xs ih =>
    let q := bareStep a pat u r (.leaf (.one (.sym x.val)))
    let packet := textPacket pat.1 fs (some (.raw x.val)) 0
    have eqn := text_packet_sweep a pat u fs rows (some (.raw x.val)) 0 q
    change sweep _ fs _ (lemma92TextPassPacket_pad a pat u q 0)=_ at eqn
    rw [lemma92TextPassPacket_pad_zero] at eqn
    simp only [List.foldl_cons]
    rw [show sweep (bareStep a pat u) fs (some (.raw x.val)) q = _ from eqn]
    exact ih packet.1 (text_packet_rows _ _ rows _ _) _

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassFinish -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

private theorem lemma92TextPassFinish_finish_layout (pre post : Program) :
    let entry := pre.length
    let Q := pre++packetFinishCode entry++post
    Q[entry]?=some (.bor 29 230 230) ∧
    (∀ j<(reporterPaddingCode (entry+1)).length,
      Q[entry+1+j]?=(reporterPaddingCode (entry+1))[j]?) ∧
    Q[packetBranch entry]?=some (.bltz 234 (packetBranch entry+2)) ∧
    Q[packetBranch entry+1]?=some (.jmp (packetEnd entry)) ∧
    ∀ j< lemma92TextPassFinish_topOps.length,Q[packetBranch entry+2+j]?=lemma92TextPassFinish_topOps[j]?.map Assignment.instr := by
  intro entry Q
  let first : Program := [.bor 29 230 230]
  let p := reporterPaddingCode (entry+1)
  let b : Program := [.bltz 234 (packetBranch entry+2),.jmp (packetEnd entry)]
  let k := lemma92TextPassFinish_topOps.map Assignment.instr
  have flen : first.length=1 := rfl
  have blen : b.length=2 := rfl
  have start : (pre++first++p).length=packetBranch entry := by
    simp only [List.length_append,flen,entry,p,packetBranch]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := inline_append pre first (p++b++k++post) 0 (by decide)
    simpa only [Nat.add_zero,Q,entry,packetFinishCode,first,p,b,k,List.append_assoc,List.getElem?_cons_zero,List.getElem?_cons_succ] using h
  · intro j hj
    have h := inline_append (pre++first) p (b++k++post) j hj
    simpa only [List.length_append,flen,entry,Q,packetFinishCode,first,p,b,k,List.append_assoc,List.getElem?_cons_zero,List.getElem?_cons_succ] using h
  · have h := inline_append (pre++first++p) b (k++post) 0 (by rw [blen]; decide)
    rw [start,Nat.add_zero] at h
    simpa only [Q,packetFinishCode,first,p,b,k,List.append_assoc,List.getElem?_cons_zero,List.getElem?_cons_succ] using h
  · have h := inline_append (pre++first++p) b (k++post) 1 (by rw [blen]; decide)
    rw [start] at h
    simpa only [Q,packetFinishCode,first,p,b,k,List.append_assoc,List.getElem?_cons_zero,List.getElem?_cons_succ] using h
  · intro j hj
    have h := inline_append (pre++first++p++b) k post j (by simpa [k] using hj)
    rw [List.length_append,start,blen] at h
    simpa only [Q,packetFinishCode,first,p,b,k,List.getElem?_map,List.append_assoc] using h

theorem text_packet_finish {w p c : ℕ} [NeZero p] (pre post : Program) (ω : ℕ→BitVec w)
    (z : Config w) (pc : z.pc=pre.length) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (total : ℕ) (completed : Option Label)
    (count : (z.mem 230).toNat=total) (le : total≤ pat.1)
    (flag : (z.mem 234).msb=completed.isSome)
    (xWord : ∀ x, completed=some x → (z.mem 0=z.mem 1 ↔ x=u))
    (alpha : ∀ x, completed=some x → z.mem 7=bitWord w (alphaOf x))
    (copy : z.mem 2=z.mem 1) (hw : 0< w) (fit : c+1<2^w)
    (fpFit : p*p≤2^w) (limitFit : 2*pat.1<2^w)
    (live : ReporterMemory a pat u r z.mem) :
    let entry := pre.length
    let Q := pre++packetFinishCode entry++post
    ∃ t, ReporterResult z (run Q ω z t) (packetEnd entry) z.input packetFinishCells
      a pat u (finishTextPacket a pat u r total completed) := by
  intro entry Q
  obtain ⟨first,padding,branch,jump,done⟩ := lemma92TextPassFinish_finish_layout pre post
  change Q[packetBranch entry]?=some (.bltz 234 (packetBranch entry+2)) at branch
  change Q[packetBranch entry+1]?=some (.jmp (packetEnd entry)) at jump
  let l := z.assign 29 (z.mem 230)
  have fetch : Q[z.pc]?=some (.bor 29 230 230) := by rw [pc]; exact first
  have setup : run Q ω z 1=l := by simp [run,step,fetch,l]
  have lp : l.pc=entry+1 := congrArg (·+1) pc
  have save (i : ℕ) (ne : i≠29) : l.mem i=z.mem i := Function.update_of_ne ne _ _
  have atPad : ∀ j<(reporterPaddingCode l.pc).length,Q[l.pc+j]?=(reporterPaddingCode l.pc)[j]? :=
    lp.symm ▸ padding
  have at29 : (l.mem 29).toNat=total := by simpa [l,Config.assign] using count
  have lm := live.congrOn (fun j hj=> save j (fun e=> by subst j; revert hj; decide))
  obtain ⟨t,pr⟩ := padding_refines_reporter Q ω l a pat u r total atPad hw fit fpFit
    (by omega) limitFit at29 lm
  let d := run Q ω l t
  let rp := bareStep a pat u r (.leaf (.padding total))
  have location : d.pc=packetBranch entry := pr.pc.trans (by rw [lp]; rfl)
  have frame (i : ℕ) (h : i∉reporterPaddingFootprint) (ne : i≠29) :
      d.mem i=z.mem i := (pr.frame i h).trans (save i ne)
  have atD : run Q ω z (1+t)=d := by rw [run_add,setup]
  have subtotal : ReporterResult z d (packetBranch entry) z.input packetFinishCells a pat u rp := by
    refine ⟨location,pr.input,pr.output,pr.coins,?_,?_,pr.memory⟩
    · intro i hi
      rcases Finset.mem_union.mp (pr.footprint hi) with old|hw
      · change i∈insert 29 z.written at old
        rcases Finset.mem_insert.mp old with rfl|h
        · exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
        · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
    · intro i hi
      have h : i≠29 ∧ i∉reporterPaddingFootprint ∧ i∉reporterDoneCells := by
        simpa only [packetFinishCells,Finset.mem_insert,Finset.mem_union,not_or] using hi
      exact frame i h.2.1 h.1
  have dflag : (d.mem 234).msb=completed.isSome := by rw [frame 234 (by decide) (by decide),flag]
  cases completed with
  | none =>
    have skip : run Q ω d 2={d with pc:=packetEnd entry} := by
      simp [run,Function.iterate_succ_apply',step,location,branch,jump,dflag]
    refine ⟨(1+t)+2,?_⟩
    rw [run_add,atD,skip]
    exact ⟨rfl,subtotal.input,subtotal.output,subtotal.coins,subtotal.footprint,subtotal.frame,subtotal.memory⟩
  | some x =>
    let s := {d with pc:=packetBranch entry+2}
    have take : run Q ω d 1=s := by simp [run,step,location,branch,dflag,s]
    have eqn : s.mem 0=s.mem 1 ↔ x=u := by
      change d.mem 0=d.mem 1 ↔ x=u
      rw [frame 0 (by decide) (by decide),frame 1 (by decide) (by decide)]
      exact xWord x rfl
    have cp : s.mem 2=s.mem 1 := by
      change d.mem 2=d.mem 1
      rw [frame 2 (by decide) (by decide),frame 1 (by decide) (by decide),copy]
    have incoming : s.mem 7=bitWord w (alphaOf x) :=
      (frame 7 (by decide) (by decide)).trans (alpha x rfl)
    have finished := done_refines_reporter Q ω s a pat u x rp done eqn cp incoming hw fit pr.memory
    refine ⟨((1+t)+1)+lemma92TextPassFinish_topOps.length,?_⟩
    rw [run_add,run_add,atD,take]
    refine ⟨finished.pc,finished.input.trans subtotal.input,finished.output.trans subtotal.output,
      finished.coins.trans subtotal.coins,?_,?_,finished.memory⟩
    · intro i hi
      rcases Finset.mem_union.mp (finished.footprint hi) with old|h
      · exact subtotal.footprint old
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    · intro i hi
      exact (finished.frame i (fun h=> hi (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))).trans
        (subtotal.frame i hi)

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPublic -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem packet_public_arrival {S : Type} {w σ p c : ℕ} [NeZero p]
    (pre body post : Program) (P T : List (Fin σ)) (ω : ℕ→BitVec w)
    (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (fs : List (FlatStage LeafItem S)) (i : ℕ) (hi : i< T.length)
    (z : Config w) (pc : z.pc=pre.length) (live : ReporterMemory a pat u r z.mem)
    (hm : 1≤ P.length) (clockFits : 4*P.length<2^w) (countFits : c+1<2^w)
    (square : p*p≤2^w) (residue : σ< p) (limitFits : 2*pat.1<2^w)
    (clock : (z.mem 32).toNat=2*P.length-1-(P.length+i))
    (length : z.output.length=i+1-P.length) (arena : Finset ℕ)
    (rowsAt : List (FlatStage LeafItem S) → (ℕ→BitVec w) → Prop)
    (frame : ∀ fs mem mem', rowsAt fs mem →
      (∀ j, 36 ≤ j → mem' j=mem j) → rowsAt fs mem') :
    let left := pre++textLeafInputCode++body
    let emit := reporterEmitCode (packetEnd left.length) pre.length
    let Q := left++packetFinishCode left.length++(emit++post)
    let x := T[i]
    let packet := textPacket pat.1 fs (some (.raw x.val)) 0
    let raw := bareStep a pat u r (.leaf (.one (.sym x.val)))
    let input := feed z [(streamWords P T).getD (P.length+i) 0]
    let l := run Q ω input textLeafInputCode.length
    streamState Q P T ω (P.length+i)=some z →
    ((l.mem 0).toNat=x.val → l.mem 7=bitWord w (alphaOf (.raw x.val)) →
      ReporterMemory a pat u raw l.mem →
      ∃ e, Reach Q ω l e ∧ e.pc=left.length ∧ e.input=l.input ∧ e.output=l.output ∧
        e.coinPos=l.coinPos ∧ e.written⊆l.written∪arena ∧ e.mem 32=l.mem 32 ∧
        ReporterMemory a pat u raw e.mem ∧ (e.mem 230).toNat=packet.2.1 ∧
        (e.mem 234).msb=packet.2.2.isSome ∧ e.mem 2=e.mem 1 ∧
        (∀ y, packet.2.2=some y → (e.mem 0=e.mem 1 ↔ y=u)) ∧
        (∀ y, packet.2.2=some y → e.mem 7=bitWord w (alphaOf y)) ∧ e.mem 1=z.mem 1 ∧ rowsAt packet.1 e.mem) →
    ∃ d, streamState Q P T ω (P.length+i+1)=some d ∧ d.pc=pre.length ∧
      ReporterMemory a pat u (packetTextTick a pat u (fs,r) x).2 d.mem ∧
      (d.mem 32).toNat=2*P.length-1-(P.length+i+1) ∧ d.output.length=i+2-P.length ∧
      (P.length ≤ i+1 → d.output[i+1-P.length]?=some (packetTextTick a pat u (fs,r) x).2.hit.toNat) ∧
      d.coinPos=z.coinPos ∧ rowsAt packet.1 d.mem ∧ d.mem 1=z.mem 1 ∧ d.mem 2=d.mem 1 ∧
      d.written⊆z.written∪(arena∪Finset.range 36) ∧
      ∀ t, (run Q ω input t).written⊆z.written∪(arena∪Finset.range 36) := by
  intro left emit Q x packet raw input l prev lanes
  have hw : 0< w := by by_contra! h; simp_all
  have small : x.val+1< p := by have := x.isLt; omega
  have safe : x.val+1<2^w := small.trans_le ((Nat.le_mul_of_pos_right p (by omega)).trans square)
  have data : input.input=[x.val+1] := by
    change [(streamWords P T).getD (P.length+i) 0]=_
    rw [streamWords,append_map_word _ P T _ i hi]
  have leaf (j : ℕ) (hj : j< textLeafInputCode.length) :
      Q[pre.length+j]?=textLeafInputCode[j]? := by
    simpa only [Q,left,List.append_assoc] using inline_append pre textLeafInputCode
      (body++packetFinishCode left.length++emit++post) j hj
  obtain ⟨rawRun,word,ann⟩ := text_leaf_refines_reporter Q ω input a pat u r x.val []
    (by simpa only [input,feed,pc] using leaf) data safe small hw countFits square live
  obtain ⟨e,go,ep,ei,eo,ec,ew,ecount,emem,amt,flag,copy,eqn,topAlpha,symbol,nextRows⟩ :=
    lanes word ann rawRun.memory
  obtain ⟨t,fin⟩ := text_packet_finish left (emit++post) ω e ep a pat u raw packet.2.1 packet.2.2
    amt (text_packet_fits _ _ _ _ (Nat.zero_le _)) flag eqn topAlpha copy hw countFits square
    limitFits emem
  let f := run Q ω e t
  have fp : f.pc=packetEnd left.length := fin.pc
  have ready : ReporterMemory a pat u (packetTextTick a pat u (fs,r) x).2 f.mem := fin.memory
  have readAt : Q[pre.length]?=some (.read 28) := by
    calc
      _ = textLeafInputCode[0]? := by simpa only [Nat.add_zero] using leaf 0 (by decide)
      _ = _ := rfl
  have endOf : (left++packetFinishCode left.length).length=packetEnd left.length := by
    simp [packetFinishCode,packetEnd,packetBranch,List.length_append]
    omega
  have emitting (j : ℕ) (hj : j<6) :
      Q[packetEnd left.length+j]?=emit[j]? := by
    have h := inline_append (left++packetFinishCode left.length) emit post j (by exact hj)
    simpa only [endOf,List.append_assoc,Q] using h
  have path : Reach Q ω input f :=
    (show Reach Q ω input l from ⟨textLeafInputCode.length,rfl⟩).trans (go.trans ⟨t,rfl⟩)
  have empty : f.input=[] := fin.input.trans (ei.trans rawRun.input)
  have unit : (f.mem 8).toNat=1 := (congrArg BitVec.toNat ready.parameters.unit).trans (BitVec.toNat_one hw)
  have timer : (f.mem 32).toNat=2*P.length-1-(P.length+i) := by
    rw [fin.frame 32 (by decide),ecount,rawRun.frame 32 (by decide)]; exact clock
  have out : f.output=z.output := fin.output.trans (eo.trans rawRun.output)
  have old : f.output.length=P.length+i+1-2*P.length := by rw [out,length]; omega
  obtain ⟨atD,nextClock,nextSize,answer,keep,bound⟩ := reporter_stream_return emitting readAt P T ω
    (P.length+i) z f prev path fp empty unit timer clockFits hm old
  let d := run Q ω f 4
  obtain ⟨dp,di,coins,_,_,_,_⟩ := reporter_emit_update emitting ω f fp unit _ timer
    (by
      have bound : max (2*P.length-1-(P.length+i)) 1 ≤ 2*P.length := by omega
      omega)
  have dyn : ReporterMemory a pat u (packetTextTick a pat u (fs,r) x).2 d.mem :=
    ready.congrOn (fun j hj => keep j (fun e=> by subst j; revert hj; decide)
      (fun e=> by subst j; revert hj; decide))
  have finSmall : packetFinishCells⊆Finset.range 36 := by decide
  have leafSmall : textLeafCells⊆Finset.range 36 := by decide
  have charge : d.written ⊆ z.written∪(arena∪Finset.range 36) := by
    intro k hk
    rcases Finset.mem_insert.mp (bound hk) with rfl|s
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by decide))
    rcases Finset.mem_insert.mp s with rfl|s
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by decide))
    rcases Finset.mem_union.mp (fin.footprint s) with s|s
    · rcases Finset.mem_union.mp (ew s) with s|s
      · rcases Finset.mem_union.mp (rawRun.footprint s) with s|s
        · exact Finset.mem_union_left _ s
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (leafSmall s))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ s)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (finSmall s))
  have bank : rowsAt packet.1 d.mem := by
    apply frame _ _ _ nextRows
    intro j hj
    rw [keep j (by omega) (by omega),fin.frame j (fun h=> by
      have low := Finset.mem_range.mp (finSmall h)
      omega)]
  refine ⟨d,atD,dp,dyn,nextClock,nextSize.trans (by omega),?_,
    coins.trans (fin.coins.trans (ec.trans rawRun.coins)),bank,?_,?_,charge,?_⟩
  · intro due
    rw [show i+1-P.length=P.length+i+1-2*P.length by omega,
      answer (by omega),ready.hit]
    cases (packetTextTick a pat u (fs,r) x).2.hit <;> simp [bitWord,BitVec.toNat_one hw]
  · rw [keep 1 (by decide) (by decide),fin.frame 1 (by decide),symbol]
  · rw [keep 2 (by decide) (by decide),keep 1 (by decide) (by decide),fin.frame 2 (by decide),fin.frame 1 (by decide),copy]
  · obtain ⟨ticks,atEnd⟩ := path.trans (show Reach Q ω f d from ⟨4,rfl⟩)
    have stopped : IsCompleted Q d := ⟨⟨28,dp.symm ▸ readAt⟩,di.trans empty⟩
    intro j
    rcases le_total j ticks with le|le
    · exact (PackedRAM.run_written_mono Q ω input le).trans (atEnd.symm ▸ charge)
    · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
      rwa [run_add,atEnd,run_of_completed Q ω stopped]

end ExactPatternStream.MachineProof
end

/- Stage.FlatText -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem trainedLane_events {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer)
    (es : List TextEvent) :
    (events singleFlat (trainedLane n s j d) es).2=textStep n s j d es := by
  unfold trainedLane textStep
  exact flat_lane_level ..

private theorem lemma92FlatText_flat_append (fs gs : List (FlatStage LeafItem LaneMemory)) (es : List TextEvent) :
    flatSequence (fs++gs) es=flatSequence gs (flatSequence fs es) := by
  induction fs generalizing es with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem lanes_model {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ) (es : List TextEvent) :
    flatSequence (lanes P s n j) es=textCascade P s n es j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lanes,lemma92FlatText_flat_append,ih]
    exact trainedLane_events ..

end ExactPatternStream.ImplementationProof
end

/- Stage.StreamHandlers -/
section
namespace ExactPatternStream.Dispatch

variable {S T R A B C : Type}

theorem feed_thenDo (h : Handler S A B) (g : Handler T B C) (sink : R → C → R)
    (s : S) (t : T) (acc : R) (es : List A) :
    ((h.thenDo g).feed sink (s,t) acc es).2 =
      ((h.feed (fun q x=> g.push sink q.1 q.2 x) s (t,acc) es).2).2 := by
  induction es generalizing s t acc with
  | nil => rfl
  | cons x xs ih => exact ih _ _ _

theorem streams_thenDo {h : Handler S A B} {g : Handler T B C} {s : S} {t : T}
    {f : List A → List B} {k : List B → List C} (hf : Streams h s f) (hk : Streams g t k) :
    Streams (h.thenDo g) (s,t) (k ∘ f) := by
  intro R sink acc es
  rw [feed_thenDo,hf]
  exact hk _ sink acc (f es)

theorem streams_mapOut {h : Handler S A B} {s : S} {spec : List A → List B}
    (hs : Streams h s spec) (f : B → C) :
    Streams (h.mapOut f) s (fun xs=>(spec xs).map f) := by
  intro R sink acc es
  change (h.feed (fun r v=> sink r (f v)) s acc es).2=_
  rw [hs,List.foldl_map]

theorem pairedInput_streams (first second : A → B) :
    Streams (pairedInput first second) () (fun xs=> xs.flatMap (fun a=>[first a,second a])) := by
  intro R sink acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    change ((pairedInput first second).feed sink () (sink (sink acc (first a)) (second a)) xs).2 = _
    rw [ih]
    simp

end ExactPatternStream.Dispatch
end

/- Stage.EventLevelHandlers -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

variable {I A B D R : Type}

theorem markersTo_eq (sink : R → LevelEvent I (Label×Bool) → R) (item : I) (marker : Label)
    (n : ℕ) (acc : R) : markersTo sink item marker n acc=(markerEvents item marker n).foldl sink acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact ih _

theorem pad_dispatch {R : Type} (u v marker : Label) (c : ℕ) (item : I)
    (sink : R → LevelEvent I (Label×Bool) → R) (q : TriggerState c) (r : Fin (c+2))
    (acc : R) (es : List (LevelEvent I Label)) :
    ((padHandler u v marker c item).feed sink (q,r) acc es).2 =
      (padForward u v marker c item q r es).foldl sink acc := by
  induction es generalizing q r acc with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      exact ih q r (sink acc (.leaf x))
    | done a =>
      cases hit : triggerHit u v c q a <;>
        simp only [Handler.feed,List.foldl_cons,padHandler,hit,Bool.false_eq_true,if_false,
          if_true,padNext,padForward,padPacket,padEmit,List.foldl_append,List.foldl_nil,
          markersTo_eq] at *
      all_goals apply ih

end ExactPatternStream.ImplementationProof
end

/- Stage.BoundedLevelHandler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

variable {I A B D R : Type}

theorem bounded_dispatch (c : ℕ) (init : D) (step : D→A→D) (finish : D→B)
    (sink : R→LevelEvent I B→R) (q : Fin (c+2)) (d : D) (acc : R) (es : List (LevelEvent I A)) :
    ((boundedGroupHandler c init step finish).feed sink (q,d) acc es).2 =
      (groupFeed c init step finish q.val d es).1.foldl sink acc := by
  induction es generalizing q d acc with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih q d (sink acc (.leaf x))
    | done a =>
      obtain ⟨n,h⟩:=q
      cases n with
      | zero => exact ih ⟨c+1,by omega⟩ init (sink acc (.done (finish (step d a))))
      | succ n => exact ih ⟨n,by omega⟩ (step d a) acc

theorem boundedLevel_streams (u v marker : Label) (c : ℕ) (item : I) (first : Bool)
    (init : D) (step : D → Label → D) (finish : D → B) :
    Streams (boundedLevel u v marker c item init step finish) (boundedStart c first init)
      (fun es=>(runLevel u v marker c item first init step finish es).1) := by
  intro R sink acc es
  unfold boundedLevel boundedStart
  rw [feed_thenDo,pad_dispatch]
  exact bounded_dispatch c (init,false) (groupBitStep step) _ sink ⟨c+1,by omega⟩ (init,false) acc _

end ExactPatternStream.ImplementationProof
end

/- Stage.CallbackCascade -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem textLayerProgram_streams {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer) :
    let p:=textLayerProgram n s j d
    Streams p.handler p.start (textStep n s j d) := by
  classical
  let e:=canonicalParent σ m d.i d.c n d.u d.v
  let seed:=levelSeed s d.i ((d.c+2)*levelBits σ m d.i)
  let fin:=fun st=> let z:=e.out st; Label.node z.1 z.2.1 z.2.2
  exact streams_mapOut (boundedLevel_streams d.u d.v (.marker d.i) d.c
    (.padding d.w : LeafItem) (decide (j=0)) (e.init seed) e.step fin) (LevelEvent.mapDone Prod.fst)

theorem directText_streams {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ) :
    let p:=directText P s n j
    Streams p.handler p.start (fun T=> textCascade P s n (rawEvents T) j) := by
  induction j with
  | zero => exact pairedInput_streams _ _
  | succ j ih => exact streams_thenDo ih (textLayerProgram_streams n s j _)

end ExactPatternStream.ImplementationProof
end

/- Stage.CallbackPackets -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

variable {S T A B C : Type}

private theorem lemma92CallbackPackets_neutralEvents (g : T → LevelEvent LeafItem B → T × List (LevelEvent LeafItem C))
    (safe : lemma92CallbackPackets_Passes g) (t : T) (xs : List (LevelEvent LeafItem B))
    (good : ∀ x∈xs,NeutralLeafEvent x) :
    ∀ y∈(events g t xs).2, NeutralLeafEvent y := by
  induction xs generalizing t with
  | nil => simp [events]
  | cons x xs ih =>
    intro y hy
    rcases List.mem_append.mp hy with hin|hin
    · exact safe.2 t x (good x (.head _)) y hin
    · exact ih (g t x).1 (fun a ha=> good a (.tail _ ha)) y hin

private theorem lemma92CallbackPackets_passes_chain {f : S → LevelEvent LeafItem A → S × List (LevelEvent LeafItem B)}
    {g : T → LevelEvent LeafItem B → T × List (LevelEvent LeafItem C)} (hf : lemma92CallbackPackets_Passes f) (hg : lemma92CallbackPackets_Passes g) :
    lemma92CallbackPackets_Passes (lemma92CallbackPackets_chain f g) := by
  constructor
  · rintro ⟨s,t⟩ x
    simp [lemma92CallbackPackets_chain,hf.1,hg.1,events]
  · rintro ⟨s,t⟩ x good y hy
    exact lemma92CallbackPackets_neutralEvents g hg t _ (hf.2 s x good) y hy

private theorem lemma92CallbackPackets_markers_neutral (w : ℕ) (marker : Label) (q : ℕ) :
    ∀ e∈markerEvents (.padding w) marker q, NeutralLeafEvent e := by
  induction q with
  | zero => simp [markerEvents]
  | succ q ih =>
    intro e he
    rcases List.mem_cons.mp he with h|h
    · subst e; trivial
    · rcases List.mem_cons.mp h with h|h
      · subst e; trivial
      · exact ih e h

private theorem lemma92CallbackPackets_padOne_models (u v marker : Label) (c w : ℕ) :
    Models (padHandler u v marker c (.padding w : LeafItem)) (lemma92CallbackPackets_padOne u v marker c w) := by
  intro R sink st acc x
  cases x with
  | leaf x => rfl
  | done a => cases h : triggerHit u v c st.1 a <;>
      simp [padHandler,lemma92CallbackPackets_padOne,padPacket,h,markersTo_eq]

private theorem lemma92CallbackPackets_padOne_passes (u v marker : Label) (c w : ℕ) :
    lemma92CallbackPackets_Passes (lemma92CallbackPackets_padOne u v marker c w) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro st x hx y hy
  cases x with
  | leaf x =>
    simp [lemma92CallbackPackets_padOne] at hy
    subst y
    cases x <;> exact hx
  | done a =>
    cases h : triggerHit u v c st.1 a with
    | false =>
      simp [lemma92CallbackPackets_padOne,padPacket,h] at hy
      subst y; trivial
    | true =>
      simp only [lemma92CallbackPackets_padOne,h,padPacket,↓reduceIte,List.mem_cons] at hy
      rcases hy with h|h
      · subst y; trivial
      · exact lemma92CallbackPackets_markers_neutral w marker _ y h

private theorem lemma92CallbackPackets_groupOne_models {D : Type} (c : ℕ) (init : D) (step : D→A→D) (finish : D→B) :
    Models (boundedGroupHandler (I:=LeafItem) c init step finish) (lemma92CallbackPackets_groupOne c init step finish) := by
  intro R sink st acc x
  cases x with
  | leaf x => rfl
  | done a =>
    obtain ⟨⟨n,b⟩,d⟩:=st
    cases n <;> rfl

private theorem lemma92CallbackPackets_groupOne_passes {D : Type} (c : ℕ) (init : D) (step : D→A→D) (finish : D→B) :
    lemma92CallbackPackets_Passes (lemma92CallbackPackets_groupOne c init step finish) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro st x hx y hy
  cases x with
  | leaf a =>
    simp [lemma92CallbackPackets_groupOne] at hy
    subst y
    cases a <;> exact hx
  | done a =>
    by_cases h : st.1.val=0 <;> simp [lemma92CallbackPackets_groupOne,h] at hy
    subst y; trivial

private theorem lemma92CallbackPackets_layer_model {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer) :
    ∃ f, Models (textLayerProgram n s j d).handler f ∧ lemma92CallbackPackets_Passes f := by
  classical
  let ev:=canonicalParent σ m d.i d.c n d.u d.v
  let init:=ev.init (levelSeed s d.i ((d.c+2)*levelBits σ m d.i))
  let fin:=fun st=> let z:=ev.out st; Label.node z.1 z.2.1 z.2.2
  let f:=lemma92CallbackPackets_padOne d.u d.v (.marker d.i) d.c d.w
  let g:=lemma92CallbackPackets_groupOne d.c (init,false) (groupBitStep ev.step) (fun z=>(fin z.1,z.2))
  let wrap:=fun x : LevelEvent LeafItem (Label×Bool)=> x.mapDone Prod.fst
  let k:=fun st x=>((lemma92CallbackPackets_chain f g st x).1,(lemma92CallbackPackets_chain f g st x).2.map wrap)
  refine ⟨k,?_,?_⟩
  · have model := thenDo_models (lemma92CallbackPackets_padOne_models d.u d.v (.marker d.i) d.c d.w)
        (lemma92CallbackPackets_groupOne_models d.c (init,false) (groupBitStep ev.step) (fun z=>(fin z.1,z.2)))
    intro R sink st acc x
    have applied := model R (fun r x=> sink r (wrap x)) st acc x
    exact applied.trans (by simp only [k,List.foldl_map] <;> rfl)
  · have safe := lemma92CallbackPackets_passes_chain (lemma92CallbackPackets_padOne_passes d.u d.v (.marker d.i) d.c d.w)
        (lemma92CallbackPackets_groupOne_passes d.c (init,false) (groupBitStep ev.step) (fun z=>(fin z.1,z.2)))
    change lemma92CallbackPackets_Passes (lemma92CallbackPackets_chain f g) at safe
    constructor
    · intro st x
      have leaf := safe.1 st x
      change ((lemma92CallbackPackets_chain f g st (.leaf x)).1,(lemma92CallbackPackets_chain f g st (.leaf x)).2.map wrap)=_
      rw [leaf] <;> rfl
    · intro st x hx y hy
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hy
      have h:=safe.2 st x hx a ha
      cases a with
      | leaf item => cases item <;> exact h
      | done a => trivial

theorem direct_model {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ) :
    ∃ f, Models (directText P s n j).handler f ∧ RawFirst f := by
  induction j with
  | zero =>
    refine ⟨fun st a=>(st,[LevelEvent.leaf (.one (.sym a.val)),.done (.raw a.val)]),?_,?_⟩
    · intro R sink st acc x; rfl
    · intro st a; refine ⟨[.done (.raw a.val)],rfl,?_⟩
      intro e he; simp at he; subst e; trivial
  | succ j ih =>
    obtain ⟨f,hf,raw⟩:=ih
    obtain ⟨g,hg,safe⟩:=lemma92CallbackPackets_layer_model n s j (textLayer (lvl (seededBuild P [] s) j))
    refine ⟨lemma92CallbackPackets_chain f g,thenDo_models hf hg,?_⟩
    rintro ⟨a,b⟩ x
    obtain ⟨tail,word,ok⟩:=raw a x
    exact ⟨(events g b tail).2,by simp [lemma92CallbackPackets_chain,word,events,safe.1],lemma92CallbackPackets_neutralEvents g safe _ _ ok⟩

theorem directText_push_packet {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ)
    (st : (directText P s n j).State) (a : Fin σ) :
    ∃ (next : (directText P s n j).State) (tail : List TextEvent), (∀ e∈tail, NeutralTextEvent e) ∧
      ∀ (R : Type) (sink : R→TextEvent→R) (acc : R),
        (directText P s n j).handler.push sink st acc a =
          (next,tail.foldl sink (sink acc (.leaf (.one (.sym a.val))))) := by
  obtain ⟨f,model,raw⟩:=direct_model P s n j
  obtain ⟨tail,word,ok⟩:=raw st a
  exact ⟨(f st a).1,tail,ok,fun R sink acc => by rw [model R sink st acc a,word,List.foldl_cons]⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportDeadline -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem latch_clock {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (z : ReportLatch p c) (es : List (LevelEvent LeafItem Label)) :
    (es.foldl (latchStep a pat u) z).scan.raw=z.scan.raw+(es.map eventRaw).sum := by
  induction es generalizing z with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp [ih,latchStep,scanStep,scanInit,eventRaw,Nat.add_assoc]

theorem report_append {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (z : ReportLatch p c) (xs ys : List (LevelEvent LeafItem Label)) :
    let v := xs.foldl (latchStep a pat u) z
    reportEvents a pat u c z.run z.scan (xs++ys)=
      reportEvents a pat u c z.run z.scan xs ++ reportEvents a pat u c v.run v.scan ys := by
  induction xs generalizing z with
  | nil => simp [reportEvents]
  | cons e es ih =>
    cases e <;> simp only [List.cons_append,List.foldl_cons,reportEvents,List.append_assoc] <;>
      first | exact congrArg (_ ++ ·) (ih (latchStep a pat u z (.leaf _)))
            | exact congrArg (_ ++ ·) (ih (latchStep a pat u z (.done _)))

private theorem lemma92OnlineReportDeadline_leaf_clock {p : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (q : ScanState p)
    (i : LeafItem) (t : ℕ) (h : t∈newPulse q (scanStep a pat q i)) : t=q.raw+itemRaw i := by
  simp only [newPulse,scanStep] at h
  split_ifs at h <;> simp_all

private theorem lemma92OnlineReportDeadline_reset_clock {p : ℕ} (pat : ℕ × ZMod p) (base t : ℕ)
    (h : t∈(scanInit pat base).accepted.toList) : t=base := by
  simp only [scanInit] at h; split at h <;> simp_all

theorem report_lower_bound {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : TriggerState c) (q : ScanState p) (es : List (LevelEvent LeafItem Label)) :
    ∀ t∈reportEvents a pat u c r q es,q.raw≤ t := by
  induction es generalizing r q with
  | nil => simp [reportEvents]
  | cons e es ih =>
    intro t ht
    cases e with
    | leaf i =>
      rw [reportEvents,List.mem_append] at ht
      rcases ht with yes|rest
      · split at yes
        · rw [lemma92OnlineReportDeadline_leaf_clock a pat q i t yes]; omega
        · simp at yes
      · exact (Nat.le_add_right q.raw _).trans (ih _ _ _ rest)
    | done v =>
      rw [reportEvents,List.mem_append] at ht
      rcases ht with yes|rest
      · split at yes
        · rw [lemma92OnlineReportDeadline_reset_clock pat q.raw t yes]
        · simp at yes
      · simpa only [scanInit] using ih (triggerRead u c r v) (scanInit pat q.raw) t rest

theorem strict_future {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : TriggerState c) (q : ScanState p) (v : ℕ) (tail : List (LevelEvent LeafItem Label)) :
    q.raw∉reportEvents a pat u c r q (.leaf (.one (.sym v))::tail) := by
  rw [reportEvents,List.mem_append]
  rintro (now|later)
  · split at now
    · have h:=lemma92OnlineReportDeadline_leaf_clock a pat q (.one (.sym v)) q.raw now
      simp [itemRaw] at h
    · simp at now
  · have h:=report_lower_bound a pat u r (scanStep a pat q (.one (.sym v))) tail _ later
    simp [scanStep,itemRaw] at h

theorem latch_deadline {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : TriggerState c) (b : ℕ) (seen suffix : List (LevelEvent LeafItem Label))
    (boundary : suffix=[] ∨ ∃ x rest,suffix=.leaf (.one (.sym x))::rest) :
    let z:=seen.foldl (latchStep a pat u) (latchInit pat u r b)
    z.hit=true ↔ z.scan.raw∈beginEvents a pat u c r b (seen++suffix) := by
  let init:=latchInit pat u r b
  let z:=seen.foldl (latchStep a pat u) init
  have localFlag:=latch_on_events a pat u r b seen
  have noLater : z.scan.raw∉reportEvents a pat u c z.run z.scan suffix := by
    rcases boundary with rfl|⟨v,tail,rfl⟩
    · simp [reportEvents]
    · exact strict_future a pat u z.run z.scan v tail
  have splitRuns := report_append a pat u init seen suffix
  change reportEvents a pat u c r (scanInit pat b) (seen++suffix)=
    reportEvents a pat u c r (scanInit pat b) seen++reportEvents a pat u c z.run z.scan suffix at splitRuns
  change z.hit=true ↔ z.scan.raw∈beginEvents a pat u c r b (seen++suffix)
  rw [show z.hit=true ↔ z.scan.raw∈beginEvents a pat u c r b seen from localFlag]
  simp only [beginEvents,splitRuns,←List.append_assoc,List.mem_append,noLater,or_false]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineOutputs -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

private theorem lemma92OnlineOutputs_neutral_sum (es : List TextEvent) (hn : ∀ e∈es,NeutralTextEvent e) :
    (es.map eventRaw).sum=0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h:=hn e (by simp)
    have z:=ih (fun x hx=> hn x (by simp [hx]))
    have zero : eventRaw e=0 := by
      cases e with
      | done => rfl
      | leaf i => cases i with
        | padding => rfl
        | one => exact False.elim h
    simp [zero,z]

private theorem lemma92OnlineOutputs_segment {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ)
    (xs : List (Fin σ)) (st : (directText P s n j).State) :
    ∃ nextState : (directText P s n j).State, ∃ es : List TextEvent,
      (es.map eventRaw).sum=xs.length ∧ lemma92OnlineOutputs_NextRaw es ∧
      ∀ (R : Type) (sink : R→TextEvent→R) (acc : R),
        (directText P s n j).handler.feed sink st acc xs=(nextState,es.foldl sink acc) := by
  induction xs generalizing st with
  | nil => exact ⟨st,[],rfl,Or.inl rfl,fun _ _ _=> rfl⟩
  | cons a xs ih =>
    obtain ⟨q,tail,neutral,hq⟩:=directText_push_packet P s n j st a
    obtain ⟨next,es,len,_,model⟩:=ih q
    refine ⟨next,.leaf (.one (.sym a.val))::(tail++es),?_,Or.inr ⟨a.val,_,rfl⟩,?_⟩
    · simp [eventRaw,itemRaw,lemma92OnlineOutputs_neutral_sum tail neutral,len,Nat.add_comm]
    · intro R sink acc
      change (directText P s n j).handler.feed sink
        (((directText P s n j).handler.push sink st acc a).1)
        (((directText P s n j).handler.push sink st acc a).2) xs=_
      rw [hq R sink acc]
      simpa only [List.foldl_cons,List.foldl_append] using
        model R sink (tail.foldl sink (sink acc (.leaf (.one (.sym a.val)))))

private theorem lemma92OnlineOutputs_append_fold {E : Type} (xs ys : List E) :
    xs.foldl (fun q x=> q++[x]) ys=ys++xs := by
  induction xs generalizing ys <;> simp [*,List.append_assoc]

theorem boundaryBit_exact {p σ : ℕ} (P pre suffix : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (hm : 1 ≤ P.length) (hmn : P.length ≤ (pre++suffix).length)
    (hn : (pre++suffix).length ≤ 2*P.length) :
    boundaryBit P s a (pre++suffix).length pre=true ↔
      ((pre.length:ℤ)-P.length)∈seededMatch P (pre++suffix) (s,a) := by
  let T:=pre++suffix
  let B:=seededBuild P [] s
  let j:=topIndex B
  let f:=freezeLevel a (lvl B j)
  let d:=directText P s T.length j
  let r:=triggerStart f.count (decide (j=0))
  let init:=latchInit f.residual f.runLabel r 0
  let sink:=latchStep a f.residual f.runLabel (c:=f.count)
  obtain ⟨mid,es,len,_,model⟩:=lemma92OnlineOutputs_segment P s T.length j pre d.start
  obtain ⟨last,rest,_,bnd,more⟩:=lemma92OnlineOutputs_segment P s T.length j suffix mid
  let collect (q : List TextEvent) (x : TextEvent) := q++[x]
  have run : d.handler.feed collect d.start [] T=(last,es++rest) := by
    change (pre++suffix).foldl _ _=_
    rw [List.foldl_append]
    change d.handler.feed collect (d.handler.feed collect d.start [] pre).1
      (d.handler.feed collect d.start [] pre).2 suffix=_
    rw [model _ collect [],more _ collect]
    apply Prod.ext
    · rfl
    change rest.foldl (fun q x=> q++[x]) (es.foldl (fun q x=> q++[x]) [])=es++rest
    rw [lemma92OnlineOutputs_append_fold,lemma92OnlineOutputs_append_fold]
    rfl
  have trace:=directText_streams P s T.length j _ collect [] T
  change (d.handler.feed collect d.start [] T).2=_ at trace
  rw [run] at trace
  have tr : es++rest=textCascade P s T.length (rawEvents T) j := by
    change es++rest=(textCascade P s T.length (rawEvents T) j).foldl collect [] at trace
    rw [show (textCascade P s T.length (rawEvents T) j).foldl collect []=
      textCascade P s T.length (rawEvents T) j by
        change (textCascade P s T.length (rawEvents T) j).foldl (fun q x=> q++[x]) []=_
        simpa using lemma92OnlineOutputs_append_fold (textCascade P s T.length (rawEvents T) j) []] at trace
    exact trace
  have clock : (es.foldl sink init).scan.raw=pre.length := by
    rw [show (es.foldl sink init).scan.raw=init.scan.raw+(es.map eventRaw).sum from latch_clock ..,len]
    simp [init,latchInit,scanInit]
  have yes:=latch_deadline a f.residual f.runLabel r 0 es rest bnd
  change (es.foldl sink init).hit=true ↔ (es.foldl sink init).scan.raw∈
    beginEvents a f.residual f.runLabel f.count r 0 (es++rest) at yes
  rw [clock,tr] at yes
  change (d.handler.feed sink d.start init pre).2.hit=true ↔ _
  rw [model _ sink init]
  exact yes.trans (matcher_pulses_exact P T s a hm hmn hn pre.length)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedMatcher -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

private theorem lemma92TrainedMatcher_compile_range {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n h : ℕ) :
    let B:=seededBuild P [] s
    compileLayers s n ((List.range h).map (fun j=> textLayer (lvl B j)))=lanes P s n h := by
  induction h with
  | zero => rfl
  | succ j ih =>
    dsimp only at ih ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,compileLayers,List.zipIdx_append,
      List.length_map,List.length_range,Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,
      List.map_nil,lanes] at ih ⊢
    rw [ih]

private theorem lemma92TrainedMatcher_raw_sweep_fold {R : Type} {σ : ℕ} (sink : R→TextEvent→R)
    (fs : List (FlatStage LeafItem LaneMemory)) (acc : R) (xs : List (Fin σ)) :
    xs.foldl (fun q x => sweep sink q.1 (some (.raw x.val)) (sink q.2 (.leaf (.one (.sym x.val))))) (fs,acc) =
      sweepHandler.feed sink fs acc (rawEvents xs) := by
  induction xs generalizing fs acc with
  | nil => rfl
  | cons x xs ih =>
    change xs.foldl _ _=sweepHandler.feed sink fs acc
      (.leaf (.one (.sym x.val)) :: .done (.raw x.val) :: rawEvents xs)
    exact ih _ _

theorem learnedBit_exact {σ p : ℕ} (P pre suf : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (hm : 1 ≤ P.length) (hmn : P.length ≤ (pre++suf).length)
    (hn : (pre++suf).length ≤ 2*P.length) :
    learnedBit s a (pre++suf).length (learnPattern s a (pre++suf).length (rawEvents P)) pre=true ↔
      ((pre.length:ℤ)-P.length)∈seededMatch P (pre++suf) (s,a) := by
  let T:=pre++suf
  let B:=seededBuild P [] s
  let j:=topIndex B
  let f:=freezeLevel a (lvl B j)
  have learned:=learnPattern_correct P T s a hm hmn hn
  have saved : learnedView a (seededBuild P T s) 0=learnedView a B 0 := by
    unfold learnedView
    rw [←pattern_height P T s]
    dsimp only
    congr 1
    · apply List.map_congr_left
      intro i _
      let proj (v : FrozenLevel p) : TextLayer:=⟨v.index,v.width,v.count,v.triggerU,v.triggerV⟩
      exact congrArg proj (frozen_at P T s a i).symm
    · exact congrArg FrozenLevel.runLabel (frozen_at P T s a j).symm
    · exact congrArg FrozenLevel.count (frozen_at P T s a j).symm
    · exact congrArg FrozenLevel.residual (frozen_at P T s a j).symm
  rw [learned,saved]
  let r:=triggerStart f.count (decide (j=0))
  let init:=latchInit f.residual f.runLabel r 0
  let sink:=latchStep a f.residual f.runLabel (c:=f.count)
  have hLayers : (learnedView a B 0).layers=(List.range j).map (fun i=> textLayer (lvl B i)) := by
    simp [learnedView,j,List.range_eq_range']
  have height : (learnedView a B 0).layers.length=j := by rw [hLayers];simp
  have hSymbol : (learnedView a B 0).symbol=f.runLabel := rfl
  have hCount : (learnedView a B 0).count=f.count := rfl
  have hResidual : (learnedView a B 0).residual=f.residual := rfl
  have bit : learnedBit s a T.length (learnedView a B 0) pre=boundaryBit P s a T.length pre := by
    unfold learnedBit boundaryBit
    dsimp only
    rw [height,hLayers,hSymbol,hCount,hResidual,lemma92TrainedMatcher_compile_range,lemma92TrainedMatcher_raw_sweep_fold,sweep_correct,lanes_model]
    let d:=directText P s T.length j
    change ((textCascade P s T.length (rawEvents pre) j).foldl sink init).hit=
      (d.handler.feed sink d.start init pre).2.hit
    exact congrArg ReportLatch.hit (directText_streams P s T.length j _ sink init pre).symm
  rw [bit]
  exact boundaryBit_exact P pre suf s a hm hmn hn

end ExactPatternStream.ImplementationProof
end

/- Stage.BareTrainedMatcher -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

private theorem lemma92BareTrainedMatcher_raw_sweep {R : Type} {σ : ℕ} (sink : R → TextEvent → R)
    (stages : List (FlatStage LeafItem LaneMemory)) (init : R) (xs : List (Fin σ)) :
    (xs.foldl (fun q x =>
      sweep sink q.1 (some (.raw x.val)) (sink q.2 (.leaf (.one (.sym x.val)))))
      (stages,init)).2 = (flatSequence stages (rawEvents xs)).foldl sink init := by
  have feed (fs : List (FlatStage LeafItem LaneMemory)) (acc : R) (ys : List (Fin σ)) :
      ys.foldl (fun q x => sweep sink q.1 (some (.raw x.val))
        (sink q.2 (.leaf (.one (.sym x.val))))) (fs,acc) =
        sweepHandler.feed sink fs acc (rawEvents ys) := by
    induction ys generalizing fs acc with
    | nil => rfl
    | cons y ys ih =>
      change ys.foldl _ _ = sweepHandler.feed sink fs acc
        (.leaf (.one (.sym y.val)) :: .done (.raw y.val) :: rawEvents ys)
      exact ih _ _
  rw [feed,sweep_correct]

theorem bare_trained_bit_eq {σ m p : ℕ} (s : Seeds σ m) (a : ZMod p) (n : ℕ)
    (pat : LearnedPattern p) (input : List (Fin σ)) :
    bareTrainedBit s a n pat input = learnedBit s a n pat input := by
  unfold bareTrainedBit learnedBit
  dsimp only
  rw [lemma92BareTrainedMatcher_raw_sweep,lemma92BareTrainedMatcher_raw_sweep]
  exact congrArg BareLatch.hit (bare_stream _ _ _ _ 0 _)

theorem bare_trained_bit_exact {σ p : ℕ} (P pre suf : List (Fin σ))
    (s : Seeds σ P.length) (a : ZMod p) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ (pre++suf).length) (hn : (pre++suf).length ≤ 2*P.length) :
    bareTrainedBit s a (pre++suf).length (learnPattern s a (pre++suf).length (rawEvents P)) pre = true ↔
      ((pre.length : ℤ)-P.length) ∈ seededMatch P (pre++suf) (s,a) := by
  rw [bare_trained_bit_eq]
  exact learnedBit_exact P pre suf s a hm hmn hn

theorem bare_trained_answers {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length) (hn : T.length ≤ 2*P.length) :
    let pat := learnPattern s a T.length (rawEvents P)
    (List.range (T.length+1-P.length)).map (fun j =>
      if bareTrainedBit s a T.length pat (T.take (P.length+j)) then 1 else 0) =
      answersOf P T (seededMatch P T (s,a)) := by
  dsimp only
  rw [MainProof.answers_eq_map]
  apply List.map_congr_left
  intro j hj
  have fits : P.length+j ≤ T.length := by
    have := List.mem_range.mp hj
    omega
  let pre := T.take (P.length+j)
  let suf := T.drop (P.length+j)
  have whole : pre++suf = T := List.take_append_drop _ _
  have answer := bare_trained_bit_exact P pre suf s a hm (by rwa [whole]) (by rwa [whole])
  rw [whole] at answer
  have len : pre.length = P.length+j := List.length_take_of_le fits
  have start : (pre.length : ℤ) - P.length = (j : ℤ) := by rw [len,Nat.cast_add]; ring
  rw [start] at answer
  change (if bareTrainedBit s a T.length (learnPattern s a T.length (rawEvents P)) pre = true
    then 1 else 0) = _
  simp only [answer]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassDeadlines -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem packet_text_bit {σ m p : ℕ} (s : Seeds σ m) (a : ZMod p) (n : ℕ)
    (pat : LearnedPattern p) (pre : List (Fin σ)) :
    packetTextBit s a n pat pre=bareTrainedBit s a n pat pre := by
  have rows : PaddingRows (compileLayers s n pat.layers) := by
    intro f hf
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hf
    rfl
  unfold packetTextBit bareTrainedBit
  dsimp only
  rw [packet_text_fold a pat.residual pat.symbol pre _ rows]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassOnInput -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport Dispatch

private theorem lemma92TextPassOnInput_packet_final_words {σ p : ℕ} (P T : List (Fin σ))
    (s : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length)
    (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (out : List ℕ)
    (len : out.length=T.length+1-P.length)
    (bits : ∀ j < T.length+1-P.length, out[j]? = some
      (packetTextBit s a T.length (learnPattern s a T.length (rawEvents P))
        (T.take (P.length+j))).toNat) : out=answersOf P T (seededMatch P T (s,a)) := by
  let pat:=learnPattern s a T.length (rawEvents P)
  apply Eq.trans _ (bare_trained_answers P T s a hm hmn hn)
  apply List.ext_getElem
  · simpa only [List.length_map,List.length_range] using len
  · intro j hj hmapped
    have bound : j< T.length+1-P.length := hj.trans_eq len
    have bit := bits j bound
    rw [List.getElem?_eq_getElem hj,packet_text_bit] at bit
    rw [List.getElem_map,List.getElem_range]
    have v := Option.some.inj bit
    rw [v]
    cases bareTrainedBit s a T.length pat (T.take (P.length+j)) <;> rfl

theorem packet_public_text_on_input {w σ p : ℕ} [NeZero p] (pre body post : Program)
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (ω : ℕ→BitVec w)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (clockFit : 4*P.length<2^w) (square : p*p≤2^w) (residue : σ< p)
    (arena : Finset ℕ) (terminal : BitVec w)
    (rowsAt : ℕ → List (FlatStage LeafItem LaneMemory) → (ℕ→BitVec w) → Prop)
    (frame : ∀ i fs mem mem', rowsAt i fs mem → (∀ j, 36 ≤ j → mem' j=mem j) → rowsAt i fs mem') :
    let left:=pre++textLeafInputCode++body
    let Q:=left++packetFinishCode left.length++(reporterEmitCode (packetEnd left.length) pre.length++post)
    let pat:=learnPattern seed a T.length (rawEvents P)
    let initial:=bareInit pat.residual pat.symbol (triggerStart pat.count (decide (pat.layers.length=0)))
    let rows:=compileLayers seed T.length pat.layers
    pat.count+1<2^w → 2*pat.residual.1<2^w →
    (∀ i : ℕ, ∀ hi : i< T.length,
      let st:=(T.take i).foldl (packetTextTick a pat.residual pat.symbol) (rows,initial)
      let raw:=bareStep a pat.residual pat.symbol st.2 (.leaf (.one (.sym T[i].val)))
      PacketLaneStep Q ω (pre.length+textLeafInputCode.length) left.length
        a pat.residual pat.symbol terminal arena (rowsAt i) (rowsAt (i+1)) T[i] st.1 raw) →
    ∀ z : Config w, streamState Q P T ω P.length=some z → z.pc=pre.length →
      z.output=[] → (z.mem 32).toNat=2*P.length-1-P.length →
      z.mem 1=terminal → z.mem 2=z.mem 1 → rowsAt 0 rows z.mem →
      ReporterMemory a pat.residual pat.symbol initial z.mem →
    ∀ i≤ T.length, ∃ d, streamState Q P T ω (P.length+i)=some d ∧
      d.output.length=i+1-P.length ∧
      (∀ j < i+1-P.length,d.output[j]?=some
        (packetTextBit seed a T.length pat (T.take (P.length+j))).toNat) ∧
      (i=T.length → d.output=answersOf P T (seededMatch P T (seed,a))) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪(arena∪Finset.range 36) ∧
      (i< T.length → ∀ t, (run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t).written
        ⊆z.written∪(arena∪Finset.range 36)) := by
  intro left Q pat initial rows countFit limitFit core z atZ zp quiet clock symbol copy bank rep
  let state (i : ℕ) := (T.take i).foldl (packetTextTick a pat.residual pat.symbol) (rows,initial)
  let cells := arena∪Finset.range 36
  have one (i : ℕ) (hi : i< T.length) (d : Config w)
      (atD : streamState Q P T ω (P.length+i)=some d) (dp : d.pc=pre.length)
      (symbolD : d.mem 1=terminal) (copyD : d.mem 2=d.mem 1)
      (bankD : rowsAt i (state i).1 d.mem)
      (live : ReporterMemory a pat.residual pat.symbol (state i).2 d.mem)
      (timer : (d.mem 32).toNat=2*P.length-1-(P.length+i))
      (len : d.output.length=i+1-P.length) :
      let next:=packetTextTick a pat.residual pat.symbol (state i) T[i]
      ∃ e, streamState Q P T ω (P.length+i+1)=some e ∧ e.pc=pre.length ∧
        ReporterMemory a pat.residual pat.symbol next.2 e.mem ∧
        (e.mem 32).toNat=2*P.length-1-(P.length+i+1) ∧ e.output.length=i+2-P.length ∧
        (P.length ≤ i+1 → e.output[i+1-P.length]?=some next.2.hit.toNat) ∧
        e.coinPos=d.coinPos ∧ rowsAt (i+1) next.1 e.mem ∧ e.mem 1=d.mem 1 ∧ e.mem 2=e.mem 1 ∧
        e.written⊆d.written∪cells ∧
        ∀ j,(run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) j).written⊆d.written∪cells := by
    apply packet_public_arrival pre body post P T ω a pat.residual pat.symbol (state i).2
      (state i).1 i hi d dp live hm clockFit countFit square residue limitFit timer len arena
      (rowsAt (i+1)) (frame (i+1)) atD
    intro word annotation raw
    let src := feed d [(streamWords P T).getD (P.length+i) 0]
    let l := run Q ω src textLeafInputCode.length
    have small : T[i].val+1< p := by have := T[i].isLt; omega
    have symFit : T[i].val+1<2^w := small.trans_le ((Nat.le_mul_of_pos_right p (by omega)).trans square)
    have site (j : ℕ) (hj : j< textLeafInputCode.length) :
        Q[src.pc+j]?=textLeafInputCode[j]? := by
      simpa only [Q,left,src,feed,dp,List.append_assoc] using inline_append pre textLeafInputCode
        (body++packetFinishCode left.length++reporterEmitCode (packetEnd left.length) pre.length++post) j hj
    have data : src.input=[T[i].val+1] := by change [(streamWords P T).getD (P.length+i) 0]=_; rw [streamWords,append_map_word _ P T _ i hi]
    have h := (text_leaf_refines_reporter Q ω src a pat.residual pat.symbol (state i).2 T[i].val []
      site data symFit small (by by_contra! h; simp_all) countFit square live).1
    have ls : l.mem 1=terminal := (h.frame 1 (by decide)).trans symbolD
    have lc : l.mem 2=l.mem 1 := (h.frame 2 (by decide)).trans (copyD.trans (h.frame 1 (by decide)).symm)
    have lb : rowsAt i (state i).1 l.mem := frame i _ _ _ bankD (fun j hj=> h.frame j (fun bad=> by
      have small := Finset.mem_range.mp ((by decide : textLeafCells⊆Finset.range 36) bad)
      omega))
    obtain ⟨e,path,pc,inp,out,coins,w,cl,memory,total,flag,dup,eqn,alpha,sym,bank'⟩ :=
      core i hi l (h.pc.trans (congrArg (·+_) dp)) word annotation ls lc lb raw
    exact ⟨e,path,pc,inp,out,coins,w,cl,memory,total,flag,dup,eqn,alpha,sym.trans symbolD.symm,bank'⟩
  have satisfy (i : ℕ) (hi : i≤ T.length) : ∃ d, streamState Q P T ω (P.length+i)=some d ∧
      d.pc=pre.length ∧ d.mem 1=terminal ∧ d.mem 2=d.mem 1 ∧ rowsAt i (state i).1 d.mem ∧
      ReporterMemory a pat.residual pat.symbol (state i).2 d.mem ∧
      (d.mem 32).toNat=2*P.length-1-(P.length+i) ∧ d.output.length=i+1-P.length ∧
      (∀ j < i+1-P.length, d.output[j]?=some (state (P.length+j)).2.hit.toNat) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪cells := by
    induction i with
    | zero =>
      refine ⟨z,by simpa using atZ,zp,symbol,copy,bank,rep,by simpa using clock,?_,?_,rfl,Finset.subset_union_left⟩
      · simp [quiet,Nat.sub_eq_zero_of_le hm]
      · intro j hj; omega
    | succ i ih =>
      have within : i< T.length := by omega
      obtain ⟨d,atD,loc,sym,dup,im,mem,tm,len,old,cpos,space⟩ := ih within.le
      obtain ⟨e,atE,ep,em,et,el,fired,ec,er,symE,copyE,eCost,_⟩:=one i within d atD loc sym dup im mem tm len
      have slice : state (i+1)=packetTextTick a pat.residual pat.symbol (state i) T[i] := by
        simp only [state,List.take_succ_eq_append_getElem within,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have ix : P.length+(i+1)=P.length+i+1 := by omega
      have packetRows : rowsAt (i+1) (state (i+1)).1 e.mem := by rw [slice]; exact er
      have eMem : ReporterMemory a pat.residual pat.symbol (state (i+1)).2 e.mem := by rw [slice]; exact em
      have trans : d.written∪cells⊆z.written∪cells := Finset.union_subset space Finset.subset_union_right
      refine ⟨e,ix.symm ▸ atE,ep,symE.trans sym,copyE,packetRows,eMem,ix.symm ▸ et,el,?_,ec.trans cpos,eCost.trans trans⟩
      intro j hj
      by_cases earlier : j < i+1-P.length
      · exact prefix_answer (stream_output_prefix Q P T ω (show P.length+i≤ P.length+i+1 by omega) atD atE) j _ (old j earlier)
      have index : j=i+1-P.length := by omega
      have tick : P.length+j=i+1 := by omega
      rw [tick,slice,index]; exact fired (by omega)
  intro i hi
  obtain ⟨d,atD,pc,sym,dup,im,mem,tm,len,answers,coins,space⟩ := satisfy i hi
  have final : i=T.length → d.output=answersOf P T (seededMatch P T (seed,a)) := by
    rintro rfl
    exact lemma92TextPassOnInput_packet_final_words P T seed a hm hmn hn d.output len answers
  refine ⟨d,atD,len,answers,final,coins,space,?_⟩
  intro within tick
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,charge⟩ := one i within d atD pc sym dup im mem tm len
  exact (charge tick).trans (Finset.union_subset space Finset.subset_union_right)

end ExactPatternStream.MachineProof
end

open ExactPatternStream
open ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport Dispatch

theorem solution {w σ p : ℕ} [NeZero p] (pre body post : Program)
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (ω : ℕ→BitVec w)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (clockFit : 4*P.length<2^w) (square : p*p≤2^w) (residue : σ< p)
    (arena : Finset ℕ) (terminal : BitVec w)
    (rowsAt : ℕ → List (FlatStage LeafItem LaneMemory) → (ℕ→BitVec w) → Prop)
    (frame : ∀ i fs mem mem', rowsAt i fs mem → (∀ j, 36 ≤ j → mem' j=mem j) → rowsAt i fs mem') :
    let left:=pre++textLeafInputCode++body
    let Q:=left++packetFinishCode left.length++(reporterEmitCode (packetEnd left.length) pre.length++post)
    let pat:=learnPattern seed a T.length (rawEvents P)
    let initial:=bareInit pat.residual pat.symbol (triggerStart pat.count (decide (pat.layers.length=0)))
    let rows:=compileLayers seed T.length pat.layers
    pat.count+1<2^w → 2*pat.residual.1<2^w →
    (∀ i : ℕ, ∀ hi : i< T.length,
      let st:=(T.take i).foldl (packetTextTick a pat.residual pat.symbol) (rows,initial)
      let raw:=bareStep a pat.residual pat.symbol st.2 (.leaf (.one (.sym T[i].val)))
      PacketLaneStep Q ω (pre.length+textLeafInputCode.length) left.length
        a pat.residual pat.symbol terminal arena (rowsAt i) (rowsAt (i+1)) T[i] st.1 raw) →
    ∀ z : Config w, streamState Q P T ω P.length=some z → z.pc=pre.length →
      z.output=[] → (z.mem 32).toNat=2*P.length-1-P.length →
      z.mem 1=terminal → z.mem 2=z.mem 1 → rowsAt 0 rows z.mem →
      ReporterMemory a pat.residual pat.symbol initial z.mem →
    ∀ i≤ T.length, ∃ d, streamState Q P T ω (P.length+i)=some d ∧
      d.output.length=i+1-P.length ∧
      (∀ j < i+1-P.length,d.output[j]?=some
        (packetTextBit seed a T.length pat (T.take (P.length+j))).toNat) ∧
      (i=T.length → d.output=answersOf P T (seededMatch P T (seed,a))) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪(arena∪Finset.range 36) ∧
      (i< T.length → ∀ t, (run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t).written
        ⊆z.written∪(arena∪Finset.range 36)) :=
  @ExactPatternStream.MachineProof.packet_public_text_on_input w σ p inferInstance pre body post P T seed a ω hm hmn hn clockFit square residue arena terminal rowsAt frame
