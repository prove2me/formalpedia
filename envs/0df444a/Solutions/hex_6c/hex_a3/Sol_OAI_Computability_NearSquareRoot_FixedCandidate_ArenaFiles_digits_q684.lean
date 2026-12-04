-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digits_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:12.502644+00:00
-- url     : https://prove2.me/submissions/a202aac3-5231-4ef7-8d65-52533a18d097

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_78.hex_47.Def_OAIQ684E008
import Definitions.hex_bd.hex_06.Def_OAIQ684N023

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProgramCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Live stack heights in the compiled structured program

The data registers and the compiler's return-address stack are separate stacks.
Their heights are therefore combined by a maximum. Each bound holds at every
prefix of the actual execution, including the two administrative steps of a join.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Prog Schoolbook

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next_do)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ret_step)
open _root_.OAI.Computability.IntegerMultiplication.Prog (pc_good)
open _root_.OAI.Computability.IntegerMultiplication.Prog (touched_mem)
open _root_.OAI.Computability.IntegerMultiplication.Prog (update)
open _root_.OAI.Computability.NearSquareRoot.Schoolbook (stack_growth)

private theorem one_segment {A Q I : Type} {m : SM.Rule A Q I} {x y : SM.Config A Q I}
    {B : ℕ} (run : Trace (SM.advance m) x 1 y) (hx : ∀ i, (x.stack i).length ≤ B)
    (hy : ∀ i, (y.stack i).length ≤ B) : Segment m x 1 y B := by
  refine ⟨run, fun {j u} hj sub i => ?_⟩
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [trace_endpoint_unique sub (.nil x)]
    exact hx i
  · rw [trace_endpoint_unique sub run]
    exact hy i

private theorem prepend {A Q I : Type} {m : SM.Rule A Q I} {x y z : SM.Config A Q I}
    {n B : ℕ} (step : SM.advance m x = some y) (hx : ∀ i, (x.stack i).length ≤ B)
    (tail : Segment m y n z B) : Segment m x (1 + n) z B :=
  (one_segment (Trace.single step) hx (tail.height (Nat.zero_le _) (.nil y))).trans tail

variable {A : Type} [Fintype A] (U : List (Loc A))

omit [Fintype A] in
private theorem machine_height (q : Pc U) (r : Reg A) (k : List (Ptr U))
    {cap B : ℕ} (data : ∀ i, (r i).length ≤ cap) (hc : cap ≤ B) (hk : k.length ≤ B) :
    ∀ i, ((machine U q r k).stack i).length ≤ B := by
  intro i
  cases i with
  | none => simpa only [machine, List.length_map] using hk
  | some j => simpa only [machine, List.length_map] using (data j.val).trans hc

private theorem primitive {cap depth : ℕ} {Γ : Scope A} {c : Prog A} {r s : Reg A}
    (run : Prog.Run Γ c r 1 s) (start : ∀ i, (r i).length ≤ cap) (stop : ∀ i, (s i).length ≤ cap)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (pc U Γ c) r k) 1 (machine U none s k)
      (max cap (k.length + depth)) :=
  one_segment (run.compile_ok U hg ha k)
    (machine_height U _ _ _ start (Nat.le_max_left ..) (by omega))
    (machine_height U _ _ _ stop (Nat.le_max_left ..) (by omega))

private theorem compile_segment_aux {cap depth : ℕ} {Γ : Scope A} {c : Prog A}
    {r s : Reg A} {n : ℕ} (h : BoundedRun cap depth Γ c r n s)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (pc U Γ c) r k) n (machine U none s k)
      (max cap (k.length + depth)) := by
  classical
  induction h generalizing k with
  | @clock depth Γ c r n s run data ret =>
    refine ⟨run.compile_ok U hg ha k, fun {j u} hj sub i => ?_⟩
    have growth := stack_growth sub i
    cases i with
    | none =>
      simp only [machine, List.length_map] at growth
      exact growth.trans ((Nat.add_le_add_left (hj.trans ret) _).trans (Nat.le_max_right ..))
    | some l =>
      simp only [machine, List.length_map] at growth
      exact growth.trans (((Nat.add_le_add_left hj _).trans (data l.val)).trans (Nat.le_max_left ..))
  | pass data => exact primitive U .pass data data hg ha k
  | @pop depth Γ i r data =>
    apply primitive U .pop data _ hg ha k
    intro j
    by_cases eq : j = i
    · subst j
      simp only [Function.update_self, List.length_tail]
      have := data i
      omega
    · simpa only [Function.update_of_ne eq] using data j
  | @push depth Γ i v r data =>
    exact primitive U .push (BoundedRun.start (BoundedRun.push (depth := depth) (Γ := Γ) data)) data hg ha k
  | @look depth Γ i f r n s child ih =>
    have hchild (o : Option A) : Good U Γ (f o) := by
      intro l hl
      apply hg
      rw [sites]
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨o, mem_options o, hl⟩))
    apply prepend (y := machine U (pc U Γ (f (r i).head?)) r k)
    · rw [pc_good U hg]
      apply next U
      have hi := touched_mem U Γ (.look i f) (hg (sites_self _ _))
      change i ∈ used U at hi
      have e := ix_val U i hi
      dsimp [compile, machine, SM.tops]
      cases hlist : r i <;> simp [e, hlist]
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)
    · exact ih (hchild _) ha k
  | @join depth leftDepth Γ c d r n s m t left right reserve ih jh =>
    have hc : Good U Γ c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have hd : Good U Γ d := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    let p : Ptr U := ⟨(Γ,d), hd (sites_self _ _)⟩
    have ep : pc U Γ d = some p := pc_good U hd
    have first := (ih hc ha (p :: k)).mono (H' := max cap (k.length + depth)) (by
      simp only [List.length_cons]
      omega)
    have last := jh hd ha k
    have enter : SM.advance (compile U) (machine U (pc U Γ (.join c d)) r k) =
        some (machine U (pc U Γ c) r (p :: k)) := by
      rw [pc_good U hg]
      apply next_do U _ _ _ _ k (p::k) none (.push (.inr p)) (g := compile U)
      · dsimp [compile, machine, SM.tops]
        rw [ep]
        rfl
      · intro l
        cases l <;> simp [machine, update, SM.Action.perform, Function.update_of_ne]
    have front := prepend enter (machine_height U _ _ _ left.start (Nat.le_max_left ..) (by omega)) first
    have ret := one_segment (Trace.single (ret_step U s p k)) (first.height (by rfl) first.run)
      (machine_height U _ _ _ right.start (Nat.le_max_left ..) (by omega))
    rw [ep] at last
    exact (front.trans ret).trans last
  | @tie depth Γ c r n s child ih =>
    have hc : Good U (c :: Γ) c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have he : Above U (c :: Γ) := by
      intro i a hlookup
      cases i with
      | zero =>
        obtain rfl : c = a := by simpa using hlookup
        exact hc
      | succ j => simpa using ha j a (by simpa using hlookup)
    apply prepend (tail := ih hc he k)
    · rw [pc_good U hg]
      exact next U _ _ _ _ rfl
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)
  | @again depth Γ i c r n s lookup child ih =>
    have above : Above U (Γ.drop i) := by
      intro j d e
      simp only [List.getElem?_drop] at e
      simpa [List.drop_drop, add_comm] using ha _ _ e
    apply prepend (tail := ih (ha _ _ lookup) above k)
    · rw [pc_good U hg]
      apply next U
      simp [compile, lookup]
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)

/-- Compile a space-certified run in any enclosing compilation unit, with an
arbitrary incoming return stack. The cap counts the heights of compiler stacks
after each transition, including both endpoints. -/
theorem BoundedRun.compile_segment {cap depth : ℕ} {Γ : Scope A} {c : Prog A}
    {r s : Reg A} {n : ℕ} (h : BoundedRun cap depth Γ c r n s)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (some ⟨(Γ,c), hg (sites_self c Γ)⟩) r k) n
      (machine U none s k) (max cap (k.length + depth)) := by
  simpa only [pc_good U hg] using compile_segment_aux U h hg ha k

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single tape measures the unsigned distance of an arbitrary physical head -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

/-- The old sign is relevant only away from the origin sentinel. -/
theorem folded (p : ℤ) (neg : Bool) (known : p ≠ 0 → neg = decide (p<0)) (d : Move) :
    (p.natAbs : ℤ)+(foldMove (decide (p=0)) neg d).shift = ((p+d.shift).natAbs : ℤ) ∧
      (p+d.shift ≠ 0 → foldSign (decide (p=0)) neg d = decide (p+d.shift<0)) := by
  by_cases hz : p = 0
  · subst p
    cases d <;> decide +revert
  rw [known hz]
  constructor
  · by_cases hn : p < 0
    · cases d <;> simp [foldMove,Move.shift,flip,hz,hn,
        abs_of_nonpos (by omega : p ≤ 0), abs_of_nonpos (by omega : p + -1 ≤ 0),
        abs_of_nonpos (by omega : p+1 ≤ 0)] <;> omega
    · cases d <;> simp [foldMove,Move.shift,hz,hn,
        abs_of_nonneg (by omega : 0 ≤ p), abs_of_nonneg (by omega : 0 ≤ p + -1),
        abs_of_nonneg (by omega : 0 ≤ p+1)]
  · intro h
    simp only [foldSign, decide_eq_false hz, Bool.false_eq_true, ite_false, if_false]
    apply Bool.decide_congr
    cases d <;> simp [Move.shift] at * <;> omega

theorem side_natAbs (p : ℤ) (neg : Bool) (h : p ≠ 0 → neg = decide (p<0)) :
    side neg p.natAbs = p := by
  by_cases hp : p=0
  · subst p; cases neg <;> rfl
  · rw [h hp]
    cases p <;> simp [side]
    omega

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact erase-and-rewind trace on a marked visited interval. Static tracks
(such as previously installed fences) are carried unchanged. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Reset

open IntegerMultiplication IntegerMultiplication.TM

variable {A F : Type}

theorem atHead_apply {C : Type} (p : ℤ) (f : ℤ → C) (v : C) (d : Move) :
    (atHead p f).apply (v, d) =
      atHead (p + d.shift) (Function.update f p v) := by
  unfold atHead Tape.apply
  congr 1
  funext i
  simp only [Function.update_apply]
  by_cases h : i + d.shift = 0
  · simp [h, show p + d.shift + i = p by omega]
  · simp [h, show p + d.shift + i ≠ p by omega, show p + (i + d.shift) = p + d.shift + i by omega]

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlign
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following the absolute distance of a head with one physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type}

theorem asAtHead (t : Tape A) : Reset.atHead t.pos t.absolute = t := by
  cases t with
  | mk p f => simp [Reset.atHead, Tape.absolute]

theorem stay (t : Tape A) : t.apply (t.view 0,.stay) = t := by
  generalize h : t.view 0 = v
  rw [← asAtHead t] at h ⊢
  simp only [Reset.atHead,add_zero] at h
  rw [← h, Reset.atHead_apply, Function.update_eq_self]
  simp [Move.shift]

theorem here (blank marker : A) (hne : blank ≠ marker) (p : ℤ) :
    (counter blank marker p.natAbs).view 0 = marker ↔ p = 0 := by
  by_cases h : p=0 <;> simp [counter,Reset.atHead,mark,h,hne]

theorem start [DecidableEq A] [DecidableEq I] (out : I) (blank marker : A)
    (m : Rule A Q I) (x : Config A Q I) (atZero : (x.tape out).pos = 0) :
    advance (rule out blank marker x.pc m) (initial x blank) =
      some (running out blank marker false x) := by
  change some _ = some _
  congr 1
  dsimp only [running,initial]
  rw [Config.mk.injEq]
  refine ⟨rfl,?_⟩
  funext i
  cases i with
  | some i => exact stay _
  | none =>
    change (Tape.loaded blank []).apply (marker,.stay) = counter blank marker (x.tape out).pos.natAbs
    rw [atZero]
    simp only [counter, Reset.atHead, Tape.loaded, Tape.apply, Move.shift, Int.natAbs_zero,
      Nat.cast_zero, add_zero, zero_add, Tape.mk.injEq, true_and]
    funext p
    cases p <;> simp [mark]

theorem tick [DecidableEq A] [DecidableEq I] (out : I) (blank marker : A) (hne : blank ≠ marker)
    (entry : Q) (m : Rule A Q I) {x y : Config A Q I} (old : advance m x = some y)
    (neg : Bool) (known : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0)) :
    ∃ neg', ( (y.tape out).pos ≠ 0 → neg' = decide ((y.tape out).pos < 0)) ∧
      advance (rule out blank marker entry m) (running out blank marker neg x) =
        some (running out blank marker neg' y) := by
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance,h] at old
  | some o =>
    rcases o with ⟨q',op⟩
    simp [advance,h] at old
    subst y
    let p := (x.tape out).pos
    let d := (op out).2
    obtain ⟨move,sgn⟩ := folded p neg known d
    refine ⟨_,sgn,?_⟩
    have hm := Bool.decide_congr (here blank marker hne (x.tape out).pos)
    change ((rule out blank marker entry m) (.run x.pc neg) _).map _ = _
    simp only [rule,running,banks,h,Option.map_some,Option.some.injEq,Config.mk.injEq]
    refine ⟨congrArg (fun b => Phase.run q' (foldSign b neg d)) hm,?_⟩
    funext i
    cases i with
    | some _ => rfl
    | none =>
      change (counter blank marker p.natAbs).apply
        ((counter blank marker p.natAbs).view 0,foldMove (decide ((counter blank marker p.natAbs).view 0 = marker)) neg d) =
          counter blank marker (p+d.shift).natAbs
      rw [hm]
      simp only [counter,Reset.atHead,add_zero]
      change (Reset.atHead _ _).apply _ = Reset.atHead _ _
      rw [Reset.atHead_apply,Function.update_eq_self,move]

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRewind
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning the physical output head and clearing its distance counter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq I]

private theorem readMove (p : ℤ) (f : ℤ → A) (d : Move) :
    (Reset.atHead p f).apply ((Reset.atHead p f).view 0,d) = Reset.atHead (p+d.shift) f := by
  change (Reset.atHead p f).apply (f (p+0),d) = _
  rw [add_zero,Reset.atHead_apply,Function.update_eq_self]

variable [DecidableEq A] (out : I) (blank marker : A) (entry : Q) (m : Rule A Q I)
local notation "M" => rule out blank marker entry m

/-- The first physical transition following a candidate halt selects output rewind. -/
theorem dispatch (neg : Bool) (x : Config A Q I) (halt : advance m x = none)
    (sign : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0)) :
    advance M (running out blank marker neg x) =
      some (ret out blank marker neg x (x.tape out).pos.natAbs) := by
  simp [advance] at halt
  unfold advance rule running
  simp only [banks, halt, Option.map_some, Option.some.injEq]
  simp only [ret, Config.mk.injEq, true_and]
  funext i
  cases i with
  | none => exact stay _
  | some i =>
    simp only [banks, stay, outputAt]
    split
    · next h => subst i; rw [side_natAbs _ _ sign,asAtHead]
    · rfl

/-- One physical transition moves both the output and the folded distance counter
one cell toward the origin. Every other tape remains parked. -/
theorem rewindStep (hne : blank ≠ marker) (neg : Bool) (x : Config A Q I) (n : ℕ) :
    advance M (ret out blank marker neg x (n+1)) =
      some (ret out blank marker neg x n) := by
  have unmarked : (counter blank marker (n+1)).view 0 ≠ marker := by
    simp [counter,Reset.atHead,mark,hne]
    omega
  unfold advance ret rule
  simp only [banks,unmarked, decide_false, Bool.false_eq_true, ↓reduceIte,
    Option.map_some,Option.some.injEq]
  simp only [Config.mk.injEq, true_and]
  funext i
  cases i with
  | none =>
    change (counter blank marker (n+1)).apply ((counter blank marker (n+1)).view 0,.left) = _
    unfold counter
    rw [readMove]
    simp [banks,Move.shift]
  | some i =>
    by_cases h : i = out
    · subst i
      simp only [banks, outputAt, ↓reduceIte, readMove, side_step]
    · simp [banks, outputAt, h, stay]

/-- At distance zero the final transition erases the sentinel. -/
theorem finishStep (neg : Bool) (x : Config A Q I) :
    advance M (ret out blank marker neg x 0) = some (final out blank x) := by
  have atMarker : (counter blank marker 0).view 0 = marker := by
    simp [counter,Reset.atHead,mark]
  unfold advance rule ret
  simp only [banks,atMarker,decide_true, ↓reduceIte, Option.map_some,Option.some.injEq]
  simp only [final, Config.mk.injEq, true_and]
  funext i
  cases i with
  | none =>
    change (counter blank marker 0).apply (blank,.stay) = Tape.loaded blank []
    unfold counter
    rw [Reset.atHead_apply]
    simp only [Nat.cast_zero,Move.shift,add_zero,Reset.atHead,Tape.loaded,Tape.mk.injEq,true_and]
    funext k
    cases k <;> simp [mark,Function.update]
    tauto
  | some i =>
    change (outputAt out x (side neg 0) i).apply ((outputAt out x (side neg 0) i).view 0,.stay) =
      outputAt out x 0 i
    simp [stay, side]

theorem unwind (hne : blank ≠ marker) (neg : Bool) (x : Config A Q I) (n : ℕ) :
    Trace (advance M) (ret out blank marker neg x n) (n+1) (final out blank x) := by
  induction n with
  | zero => exact .single (finishStep out blank marker entry m neg x)
  | succ n ih =>
    simpa only [Nat.add_comm 1 (n+1)] using
      (Trace.cons (rewindStep out blank marker entry m hne neg x n) ih)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact logical checkpoints of the folded-distance machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq A] [DecidableEq I]

theorem sim (out : I) (blank marker : A) (hne : blank ≠ marker) (entry : Q) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (run : Trace (advance m) x n y) (neg : Bool) (known : Known out x neg) :
    ∃ neg', Known out y neg' ∧ Trace (advance (rule out blank marker entry m))
      (running out blank marker neg x) n (running out blank marker neg' y) := by
  induction run generalizing neg with
  | nil => exact ⟨neg,known,.nil _⟩
  | cons first _ ih =>
    obtain ⟨mid,hm,hs⟩ := tick out blank marker hne entry m first neg known
    obtain ⟨last,hl,tail⟩ := ih mid hm
    exact ⟨last,hl,.cons hs tail⟩

theorem checkpoint (out : I) (blank marker : A) (hne : blank ≠ marker) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (zero : (x.tape out).pos=0) (run : Trace (advance m) x n y) :
    ∃ neg, Known out y neg ∧ Trace (advance (rule out blank marker x.pc m)) (initial x blank)
      (n+1) (running out blank marker neg y) := by
  obtain ⟨b,hb,actual⟩ := sim out blank marker hne x.pc m run false (by simp [Known,zero])
  exact ⟨b,hb,by simpa only [Nat.add_comm 1] using Trace.cons (start out blank marker m x zero) actual⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignComplete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning a halted output head to zero on the same public alphabet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq A] [DecidableEq I]

/-- One setup step, one halt-dispatch step, one leftward step of the folded counter
per cell of distance, and one final step erasing the sentinel. -/
theorem complete (out : I) (blank marker : A) (hne : blank ≠ marker) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (zero : (x.tape out).pos=0)
    (run : Trace (advance m) x n y) (halt : advance m y=none) :
    Trace (advance (rule out blank marker x.pc m)) (initial x blank)
      (n+(y.tape out).pos.natAbs+3) (final out blank y) := by
  obtain ⟨neg,sign,first⟩ := checkpoint out blank marker hne m zero run
  have last := (Trace.single (dispatch out blank marker x.pc m neg y halt sign)).trans
    (unwind out blank marker x.pc m hne neg y (y.tape out).pos.natAbs)
  convert first.trans last using 1
  all_goals try with_reducible_and_instances rfl
  omega

theorem time {G P J : Type} {m : Rule G P J} {x y : Config G P J} {n : ℕ}
    (out : J) (zero : (x.tape out).pos=0) (run : Trace (advance m) x n y) :
    n+(y.tape out).pos.natAbs+3 ≤ 2*n+3 := by
  obtain ⟨lo,hi⟩ := head_excursion run out
  rw [zero] at lo hi
  have h : (y.tape out).pos.natAbs ≤ n := by
    have h' : ((y.tape out).pos.natAbs : ℤ) ≤ n := by
      rw [Int.natCast_natAbs,abs_le]
      constructor <;> omega
    exact_mod_cast h'
  omega

theorem loaded {B P J : Type} [DecidableEq J] (out : J) (blank : B)
    (x : Config B P J) (z : List B) (data : whole blank z (x.tape out)) :
    ((final out blank x).tape (some out)) = Tape.loaded blank z := by
  change outputAt out x 0 out = _
  simp only [outputAt,↓reduceIte]
  rw [show (x.tape out).absolute = (Tape.loaded blank z).absolute from data]
  exact asAtHead (Tape.loaded blank z)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From distinct visited cells to fences for repeated attempts

Unit head movements force every intermediate address between the start and
current position to have been visited. A cardinal space bound thus gives fixed
intervals about the initial heads even when the individual visited sets differ
between attempts or input values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- A unit head visits every address between its initial and final positions. -/
theorem crosses {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (left : min (x.tape i).pos (y.tape i).pos ≤ p)
    (right : p ≤ max (x.tape i).pos (y.tape i).pos) :
    ∃ j ≤ t, ∃ z, Trace (advance m) x j z ∧ (z.tape i).pos = p := by
  induction run with
  | nil x => exact ⟨0, le_rfl, x, .nil _, by simpa using le_antisymm left right⟩
  | @cons x u y n step _ ih =>
    by_cases he : (x.tape i).pos = p
    · exact ⟨0,Nat.zero_le _,x,.nil _,he⟩
    · have hd := head_excursion (Trace.single step) i
      simp only [Nat.cast_one] at hd
      obtain ⟨k,hk,z,sub,hp⟩ := ih (by omega) (by omega)
      exact ⟨1+k,by omega,z,.cons step sub,hp⟩

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Visited space of a folded follower and a return to the origin

Mapping every address on the designated tape to its absolute value covers the
follower head. A rewind that moves the two heads toward zero remains in these
same sets of addresses. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A B Q R I : Type}

/-- During an emulated transition all original head positions are preserved and
the follower head is exactly the distance of the designated head from zero. -/
theorem tracks_exact (out : I) (v : Config A Q I) (z : Config B R (Option I))
    (heads : ∀ i, (z.tape (some i)).pos = (v.tape i).pos)
    (follower : (z.tape none).pos = ((v.tape out).pos.natAbs : ℤ)) : Tracks out v z := by
  refine ⟨fun i _ => heads i, ?_, ?_, ?_, ?_⟩
  · rw [heads]; exact min_le_right _ _
  · rw [heads]; exact le_max_right _ _
  · rw [follower]; exact_mod_cast Nat.zero_le _
  · exact follower.le

/-- Original projected cells and absolute addresses of original cells cover
the alignment wrapper, including setup and all motion during the rewind. -/
theorem visits_of_prefixes {m : Rule A Q I} {machine : Rule B R (Option I)}
    {x : Config A Q I} {start : Config B R (Option I)} {n t cells : ℕ}
    (out : I) (origin : (x.tape out).pos = 0) (space : VisitsAtMost m x n cells)
    (prefixes : ∀ j ≤ t, ∀ z, Trace (advance machine) start j z →
      ∃ k ≤ n, ∃ v, Trace (advance m) x k v ∧ Tracks out v z) :
    VisitsAtMost machine start t (2*cells) := by
  classical
  obtain ⟨old,limit,cover⟩ := space
  let data : I × ℤ → Option I × ℤ := fun p => (some p.1,p.2)
  let folded : I × ℤ → Option I × ℤ := fun p => (none,p.2.natAbs)
  refine ⟨old.image data ∪ old.image folded, ?_, ?_⟩
  · have h₁ := Finset.card_union_le (old.image data) (old.image folded)
    have h₂ := Finset.card_image_le (s := old) (f := data)
    have h₃ := Finset.card_image_le (s := old) (f := folded)
    omega
  · intro j hj z run i
    obtain ⟨k,hk,v,sub,h⟩ := prefixes j hj z run
    have inside (p : ℤ) (h₁ : min 0 (v.tape out).pos ≤ p) (h₂ : p ≤ max 0 (v.tape out).pos) :
        (out,p) ∈ old := by
      obtain ⟨a,ha,w,run',hw⟩ := Uniform.crosses sub out p (origin ▸ h₁) (origin ▸ h₂)
      rw [← hw]
      exact cover a (ha.trans hk) w run' out
    cases i with
    | some i =>
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      by_cases hi : i = out
      · subst i
        exact ⟨_,inside _ h.output_lo h.output_hi,rfl⟩
      · exact ⟨_,cover k hk v sub i,by simp [data,h.parked i hi]⟩
    | none =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      let p := (z.tape none).pos
      have h₁ : 0 ≤ p := h.follower_lo
      have h₂ : p ≤ |(v.tape out).pos| := by simpa only [Int.natCast_natAbs] using h.follower_hi
      by_cases side : 0 ≤ (v.tape out).pos
      · rw [abs_of_nonneg side] at h₂
        exact ⟨_,inside p (by omega) (by omega),by simp [folded,abs_of_nonneg h₁,p]⟩
      · rw [abs_of_neg (by omega)] at h₂
        exact ⟨_,inside (-p) (by omega) (by omega),by simp [folded,abs_of_nonneg h₁,p]⟩

/-- To cover an exact simulation, it suffices to supply its checkpoints and
verify the rewind relative to its final running state. Time one is the first
logical checkpoint, after a stationary setup transition. -/
theorem visits_of_segments {m : Rule A Q I} {machine : Rule B R (Option I)}
    {x y : Config A Q I} {start last : Config B R (Option I)} {n back cells : ℕ}
    (out : I) (origin : (x.tape out).pos = 0) (space : VisitsAtMost m x n cells)
    (run : Trace (advance m) x n y) (setup : Tracks out x start)
    (logical : ∀ k ≤ n, ∃ v z, Trace (advance m) x k v ∧
      Trace (advance machine) start (k+1) z ∧ Tracks out v z)
    (finalCheckpoint : Trace (advance machine) start (n+1) last)
    (unwind : ∀ k ≤ back, ∀ z, Trace (advance machine) last k z → Tracks out y z) :
    VisitsAtMost machine start (n+1+back) (2*cells) := by
  apply visits_of_prefixes out origin space
  intro j hj z physical
  cases j with
  | zero =>
    have he := trace_endpoint_unique physical (.nil start)
    exact ⟨0,Nat.zero_le _,x,.nil _,he ▸ setup⟩
  | succ k =>
    by_cases h : k ≤ n
    · obtain ⟨v,expected,hr,hs,ht⟩ := logical k h
      exact ⟨k,h,v,hr,trace_endpoint_unique physical hs ▸ ht⟩
    · obtain ⟨mid,first,tail⟩ := trace_split physical (k := n+1) (by omega)
      obtain rfl := trace_endpoint_unique first finalCheckpoint
      exact ⟨n,le_rfl,y,run,unwind _ (by omega) _ tail⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignVisited
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical space for the folded output-position wrapper -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align

open IntegerMultiplication TM
variable {A Q I : Type}
variable (out : I) (blank marker : A)

private theorem tracks_running (neg : Bool) (x : Config A Q I) :
    Tracks out x (running out blank marker neg x) :=
  tracks_exact _ _ _ (fun _ => rfl) rfl

variable [DecidableEq I]

private theorem tracks_ret (neg : Bool) (x : Config A Q I)
    (sign : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0))
    (n : ℕ) (hn : n ≤ (x.tape out).pos.natAbs) :
    Tracks out x (ret out blank marker neg x n) := by
  have endPos := side_natAbs (x.tape out).pos neg sign
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp [ret,banks,outputAt,hi]
  · simp only [ret,banks,outputAt,↓reduceIte,Reset.atHead]
    cases neg <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · simp only [ret,banks,outputAt,↓reduceIte,Reset.atHead]
    cases neg <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.mpr hn

private theorem tracks_final (x : Config A Q I) : Tracks out x (final out blank x) := by
  exact ⟨fun i hi => by simp [final,banks,outputAt,hi],
    by simp [final,banks,outputAt,Reset.atHead],
    by simp [final,banks,outputAt,Reset.atHead],le_rfl,Int.natCast_nonneg _⟩

variable [DecidableEq A] (entry : Q) (m : Rule A Q I)
local notation "M" => rule out blank marker entry m

/-- A partial rewind uses exactly as many steps as its decrease in unsigned distance. -/
theorem rewind_prefix (hne : blank ≠ marker) (neg : Bool) (v : Config A Q I) (n k : ℕ) (hk : k ≤ n) :
    Trace (advance M) (ret out blank marker neg v n) k (ret out blank marker neg v (n-k)) := by
  induction k generalizing n with
  | zero => simpa only [Nat.sub_zero] using Trace.nil (step := advance M) (ret out blank marker neg v n)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simpa only [Nat.succ_sub_succ_eq_sub, Nat.add_comm 1] using
        Trace.cons (rewindStep out blank marker entry m hne neg v n) (ih n (by omega))

/-- After the old machine halts, each prefix charges the other tapes to their
final old cells and charges the two moving heads to the old output path. -/
theorem tracks_unwind (hne : blank ≠ marker) (neg : Bool) (v : Config A Q I) (halt : advance m v = none)
    (sign : (v.tape out).pos ≠ 0 → neg = decide ((v.tape out).pos < 0))
    {k : ℕ} {z} (hk : k ≤ (v.tape out).pos.natAbs+2)
    (tr : Trace (advance M) (running out blank marker neg v) k z) : Tracks out v z := by
  cases k with
  | zero =>
    obtain rfl := trace_endpoint_unique tr (.nil _)
    exact tracks_running out blank marker neg v
  | succ k =>
    have enter := dispatch out blank marker entry m neg v halt sign
    by_cases going : k ≤ (v.tape out).pos.natAbs
    · have sub := rewind_prefix out blank marker entry m hne neg v _ k going
      obtain rfl := trace_endpoint_unique tr (by simpa only [Nat.add_comm 1] using Trace.cons enter sub)
      exact tracks_ret out blank marker neg v sign _ (Nat.sub_le ..)
    · obtain rfl : k = (v.tape out).pos.natAbs+1 := by omega
      have done := unwind out blank marker entry m hne neg v (v.tape out).pos.natAbs
      obtain rfl := trace_endpoint_unique tr (by simpa only [Nat.add_comm 1] using Trace.cons enter done)
      exact tracks_final out blank v

/-- The whole physical boot, execution, rewind and sentinel cleanup occupy at
most twice the number of distinct cells visited by the original machine. -/
theorem visits (hne : blank ≠ marker) (m : Rule A Q I) {x y : Config A Q I} {n cells : ℕ}
    (zero : (x.tape out).pos = 0) (run : Trace (advance m) x n y) (halt : advance m y = none)
    (space : VisitsAtMost m x n cells) :
    VisitsAtMost (rule out blank marker x.pc m) (initial x blank)
      (n+(y.tape out).pos.natAbs+3) (2*cells) := by
  obtain ⟨neg,sign,checkLast⟩ := checkpoint out blank marker hne m zero run
  have cover := visits_of_segments (machine := rule out blank marker x.pc m) out zero space run
    (start := initial x blank) (last := running out blank marker neg y)
    (back := (y.tape out).pos.natAbs+2)
    (tracks_exact _ _ _ (fun _ => rfl) (by change (0 : ℤ) = _; rw [zero]; rfl)) (fun k hk => ?_)
    checkLast
    (fun _ hk _ tail => tracks_unwind out blank marker x.pc m hne neg y halt sign hk tail)
  · convert cover using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · obtain ⟨v,old,_⟩ := trace_split run hk
    obtain ⟨sn,_,steps⟩ := checkpoint out blank marker hne m zero old
    exact ⟨v,_,old,steps,tracks_running _ _ _ sn _⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width encoding of finite tape alphabets

Every source symbol occupies a nonempty block over the three-symbol tape
alphabet `Option Bool`. A source blank occupies an entirely blank block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet

namespace Code

variable {A : Type} (c : Code A)

/-- Physical address `q * width + j` carries digit `j` of source symbol `q`. -/
theorem getElem?_encodeList (xs : List A) (q : ℕ) (hq : q < xs.length) (j : Fin c.width) :
    (c.encodeList xs)[q * c.width + j.val]? = some (c.enc xs[q] j) := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    cases q with
    | zero =>
      simp only [encodeList_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero,
        List.getElem?_append_left (by simp : j.val < (c.block x).length)]
      simp [block]
    | succ q =>
      have ge : (c.block x).length ≤ (q+1) * c.width + j.val := by
        rw [length_block, Nat.succ_mul]
        omega
      rw [encodeList_cons, List.getElem?_append_right ge, length_block,
        Nat.succ_mul, show q * c.width + c.width + j.val - c.width = q * c.width + j.val by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ hq)

end Code
end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block contents on a bi-infinite physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A : Type} (c : Code A)

theorem address_injective (p q : ℤ) (d e : Fin c.width) :
    p * c.width + d.val = q * c.width + e.val ↔ p = q ∧ d = e := by
  have div (p : ℤ) (d : Fin c.width) : (p * c.width + d.val) / c.width = p := by
    rw [add_comm, Int.add_mul_ediv_right _ _ (by exact_mod_cast c.pos.ne'),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast d.isLt), zero_add]
  constructor
  · intro he
    have hp : p = q := by rw [← div p d, he, div]
    subst q
    exact ⟨rfl, Fin.ext (by exact_mod_cast add_left_cancel he)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem tape_read {G : Type} (T : TM.Tape G) : T.absolute T.pos = T.view 0 := by
  simp [TM.Tape.absolute]

theorem idleWrite {G : Type} (S : TM.Tape G) (m : TM.Move) (p : ℤ) :
    (S.apply (S.view 0,m)).absolute p = S.absolute p := by
  rw [TM.Tape.absolute_apply]
  split
  · next he => rw [he, tape_read]
  · rfl

theorem written_zero {S T} (h : SameCells c S T) (a : A) : Written c S T a 0 := by
  intro p d
  simpa using h p d

theorem written_succ {S T a} (j : Fin c.width) (h : Written c S T a j.val)
    (headAt : S.pos = T.pos * c.width + j.val) :
    Written c (S.apply (c.enc a j, .right)) T a (j.val+1) := by
  intro p d
  simp only [TM.Tape.absolute_apply, headAt, address_injective]
  rw [h p d]
  by_cases hp : p = T.pos
  · subst p
    by_cases he : d = j
    · subst d; simp
    · simp only [he, and_false, ite_false, if_false, true_and]
      split <;> split <;> simp_all [Fin.ext_iff] <;> omega
  · simp [hp]

theorem written_full {S T a} (h : Written c S T a c.width) (m : TM.Move) :
    SameCells c S (T.apply (a,m)) := by
  intro p d
  rw [h, TM.Tape.absolute_apply]
  by_cases e : p = T.pos <;> simp [e, d.isLt]

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit physical controller for fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

variable (c : Code A)

theorem aligned (a : TM.Move) :
    1 + (turn₁ a).shift + (turn₂ a).shift = a.shift := by cases a <;> rfl

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSweep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a physical trace of a block sweep from its individual transitions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {G P I : Type}

theorem sweep (m : TM.Rule G P I) (n : ℕ) (stage : ℕ → P)
    (Inv : ℕ → (I → TM.Tape G) → Prop) (S : I → TM.Tape G) (start : Inv 0 S)
    (step : ∀ j, j < n → ∀ T, Inv j T → ∃ T',
      TM.advance m ⟨stage j,T⟩ = some ⟨stage (j+1),T'⟩ ∧ Inv (j+1) T') :
    ∃ T', Trace (TM.advance m) ⟨stage 0,S⟩ n ⟨stage n,T'⟩ ∧ Inv n T' := by
  suffices h : ∀ j ≤ n, ∃ T', Trace (TM.advance m) ⟨stage 0,S⟩ j ⟨stage j,T'⟩ ∧ Inv j T' from
    h n le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨S, .nil _, start⟩
  | succ j ih =>
    obtain ⟨T,run,hT⟩ := ih (by omega)
    obtain ⟨T',next,hT'⟩ := step j (by omega) T hT
    exact ⟨T',run.trans (.single next),hT'⟩

theorem sweepAt {w : ℕ} (hw : 0 < w) (m : TM.Rule G P I) (stage : Fin w → P) (done : P)
    (Inv : ℕ → (I → TM.Tape G) → Prop) (S : I → TM.Tape G) (start : Inv 0 S)
    (step : ∀ j : Fin w, ∀ T, Inv j.val T → ∃ T',
      TM.advance m ⟨stage j,T⟩ = some ⟨atIndex w stage done (j.val+1),T'⟩ ∧ Inv (j.val+1) T') :
    ∃ T', Trace (TM.advance m) ⟨stage ⟨0,hw⟩,S⟩ w ⟨done,T'⟩ ∧ Inv w T' := by
  have h := sweep m w (atIndex w stage done) Inv S start fun j hj T hT => by
    simpa only [atIndex, hj, ↓reduceDIte] using step ⟨j,hj⟩ T hT
  simpa only [atIndex, hw, ↓reduceDIte, Nat.lt_irrefl] using h

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetExpand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding a physical input stream into fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Expand
open IntegerMultiplication TM
variable {A B : Type}

theorem word_nat (blank : B) (xs : List B) (j : ℕ) :
    word blank xs j = xs[j]?.getD blank := by simp [word, Tape.loaded, Tape.absolute]

theorem word_neg (blank : B) (xs : List B) : word blank xs (-1) = blank := rfl

theorem marked_step (blank : B) (xs : List B) (j : ℕ) (v : B) (read : word blank xs j = v) :
    Function.update (marked blank xs j) (j:ℤ) v = marked blank xs (j+1) := by
  funext p
  by_cases he : p = j
  · subst p
    simp [marked,read]
  · by_cases hl : p < j
    · simp [Function.update, marked, he, hl, show p ≤ (j : ℤ) by omega]
    · simp [Function.update, marked, he, hl, show ¬p ≤ (j : ℤ) by omega]

@[simp] theorem marked_all (blank : B) (xs : List B) : marked blank xs xs.length = word blank xs := by
  funext p
  by_cases hp : p < xs.length
  · simp [marked, hp]
  · have hg := (Nat.cast_nonneg xs.length : (0:ℤ) ≤ xs.length)
    lift p to ℕ using (by omega)
    simp [marked, hp, word_nat, List.getElem?_eq_none (by omega : xs.length ≤ p)]

theorem step {P : Type} (m : Rule B P Bool) (q q' : P) (s d : ℤ) (f g : ℤ → B)
    (v : B) (a b : Move)
    (h : m q (pair (f s) (g d)) = some (q', pair (f s,a) (v,b))) :
    advance m (cfg q s d f g) =
      some (cfg q' (s+a.shift) (d+b.shift) f (Function.update g d v)) := by
  unfold advance
  have hread : (fun i => ((cfg q s d f g).tape i).view 0) = pair (f s) (g d) := by
    funext i
    cases i <;> simp [cfg,pair,Reset.atHead]
  rw [hread]
  change (m q (pair (f s) (g d))).map _ = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq, cfg, Config.mk.injEq, true_and]
  funext i
  cases i <;> simp [pair,Reset.atHead_apply,Function.update_eq_self]

theorem move {P : Type} (m : Rule B P Bool) (q q' : P) (s d : ℤ) (f g : ℤ → B)
    (a b : Move)
    (h : m q (pair (f s) (g d)) = some (q', pair (f s,a) (g d,b))) :
    advance m (cfg q s d f g) = some (cfg q' (s+a.shift) (d+b.shift) f g) := by
  simpa only [Function.update_eq_self] using step m q q' s d f g (g d) a b h

/-- A complete fixed-length scan between two known configurations, assembled from unit moves. -/
theorem steps {G P I : Type} (m : Rule G P I) (F : ℕ → Config G P I) (n : ℕ)
    (h : ∀ j, j < n → advance m (F j) = some (F (j+1))) :
    Trace (advance m) (F 0) n (F n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih => exact (ih fun j hj => h j (by omega)).trans (.single (h k (by omega)))

end CommonAlphabet.Expand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetExpandRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact run and return-to-origin theorem for stream expansion -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Expand
open IntegerMultiplication TM
variable {A B : Type} (c : Code A) (parse : B → Option A) (put : Option Bool → B)

private theorem emit (blank : B) (xs : List A) (i : ℕ) (hi : i < xs.length) (f : ℤ → B) :
    let out := (c.encodeList xs).map put
    Trace (advance (rule c parse put))
      (cfg (.emit xs[i] (first c)) (i+1 : ℕ) (i*c.width : ℕ) f (marked blank out (i*c.width)))
      c.width (cfg .scan (i+1 : ℕ) ((i+1)*c.width : ℕ) f (marked blank out ((i+1)*c.width))) := by
  let out := (c.encodeList xs).map put
  let F (k : ℕ) : Config B (Phase A c.width) Bool := cfg (atIndex c.width (.emit xs[i]) .scan k)
    (i+1 : ℕ) (i*c.width+k : ℕ) f (marked blank out (i*c.width+k))
  have run := steps (rule c parse put) F c.width fun k hk => by
    let j : Fin c.width := ⟨k,hk⟩
    have get : word blank out (i*c.width+k : ℕ) = put (c.enc xs[i] j) := by
      rw [word_nat]
      simp only [out, List.getElem?_map]
      change ((c.encodeList xs)[i*c.width+j.val]?.map put).getD blank = _
      rw [c.getElem?_encodeList xs i hi j]
      rfl
    have one := step (rule c parse put) (.emit xs[i] j) (atIndex c.width (.emit xs[i]) .scan (k+1))
      (i+1 : ℕ) (i*c.width+k : ℕ) f (marked blank out (i*c.width+k)) (put (c.enc xs[i] j))
      .stay .right rfl
    rw [marked_step blank out _ _ get] at one
    simpa [F, atIndex, hk, j, Move.shift, add_assoc] using one
  simpa [F, atIndex, c.pos, first, Nat.succ_mul, out] using run

private theorem forward (blank : B) (xs : List A) (f : ℤ → B)
    (read : ∀ j : ℕ, parse (f j) = xs[j]?) (j : ℕ) (hj : j ≤ xs.length) :
    let out := (c.encodeList xs).map put
    Trace (advance (rule c parse put)) (cfg .scan 0 0 f (fun _ => blank)) ((c.width+1)*j)
      (cfg .scan j (j*c.width : ℕ) f (marked blank out (j*c.width))) := by
  intro out
  induction j with
  | zero => simp [out]; exact .nil _
  | succ j ih =>
    have hj' : j < xs.length := by omega
    have get : parse (f j) = some xs[j] := (read j).trans (List.getElem?_eq_getElem hj')
    have start := move (rule c parse put) .scan (.emit xs[j] (first c)) j (j*c.width : ℕ)
      f (marked blank out (j*c.width)) .right .stay (by simp [rule, pair, get])
    have h := (ih (by omega)).trans ((Trace.single (by simpa [Move.shift] using start)).trans
      (emit c parse put blank xs j hj' f))
    simpa only [Nat.mul_succ, Nat.add_comm 1 c.width] using h

private theorem skip (u d : ℤ) (f g : ℤ → B) :
    Trace (advance (rule c parse put)) (cfg (.skip (first c)) u d f g)
      c.width (cfg .back u (d-c.width) f g) := by
  let F (k : ℕ) : Config B (Phase A c.width) Bool := cfg (atIndex c.width .skip .back k) u (d-k) f g
  have run := steps (rule c parse put) F c.width fun k hk => by
    let j : Fin c.width := ⟨k,hk⟩
    have one := move (rule c parse put) (.skip j) (atIndex c.width .skip .back (k+1))
      u (d-k) f g .stay .left rfl
    simpa [F, atIndex, hk, j, Move.shift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using one
  simpa [F, atIndex, c.pos, first] using run

private theorem backward (xs : List A) (f g : ℤ → B)
    (read : ∀ j : ℕ, parse (f j) = xs[j]?) (stop : parse (f (-1)) = none)
    (j : ℕ) (hj : j ≤ xs.length) :
    Trace (advance (rule c parse put)) (cfg .back ((j:ℤ)-1) (j*c.width : ℕ) f g)
      ((c.width+1)*j+1) (cfg .done 0 0 f g) := by
  induction j with
  | zero =>
    have h := move (rule c parse put) .back .done (-1) 0 f g .right .stay
      (by simp [rule,pair,stop])
    simpa [Move.shift] using Trace.single h
  | succ j ih =>
    have hj' : j < xs.length := by omega
    have get : parse (f j) = some xs[j] := (read j).trans (List.getElem?_eq_getElem hj')
    have h := move (rule c parse put) .back (.skip (first c)) j ((j+1)*c.width : ℕ) f g
      .left .stay (by simp [rule,pair,get])
    have sk := skip c parse put ((j:ℤ)-1) ((j+1)*c.width : ℕ) f g
    have t := (Trace.single (by simpa [Move.shift, sub_eq_add_neg] using h)).trans
      ((by simpa [Nat.succ_mul,sub_eq_add_neg,add_mul] using sk : Trace _ _ _ _).trans (ih (by omega)))
    convert t using 1 <;> first | (with_reducible_and_instances rfl) | (simp [Nat.mul_succ])
    omega

/-- A public letter stream can use ordinary zero, one and separator symbols. The decoder of
a legal source cell determines its block. Blank is the scan delimiter in both directions.
The final source and destination are *loaded* tapes with both heads back at zero. -/
theorem run (blank : B) (xs : List A) (input : List B) (empty : parse blank = none)
    (read : ∀ j : ℕ, parse (word blank input j) = xs[j]?) :
    let m := rule c parse put
    let start : Config B (Phase A c.width) Bool :=
      ⟨.scan, pair (Tape.loaded blank input) (Tape.loaded blank [])⟩
    let finish : Config B (Phase A c.width) Bool :=
      ⟨.done, pair (Tape.loaded blank input) (Tape.loaded blank ((c.encodeList xs).map put))⟩
    Trace (advance m) start (2*(c.width+1)*xs.length+2) finish ∧ advance m finish = none := by
  let f := word blank input
  let out := (c.encodeList xs).map put
  have len : out.length = xs.length*c.width := by simp [out]
  have sim := forward c parse put blank xs f read xs.length le_rfl
  change Trace (advance (rule c parse put)) _ _ (cfg .scan _ _ f (marked blank out _)) at sim
  rw [← len, marked_all] at sim
  have get : parse (f xs.length) = none := by simpa using read xs.length
  have pivot := move (rule c parse put) .scan .back xs.length (xs.length*c.width : ℕ) f
    (word blank out) .left .stay (by simp [rule,pair,get])
  have back := backward c parse put xs f (word blank out) read
    (by simpa [f,word_neg] using empty) xs.length le_rfl
  have trace := sim.trans ((Trace.single (by simpa [← len, Move.shift, sub_eq_add_neg] using pivot)).trans
    (by simpa [← len, sub_eq_add_neg] using back : Trace _ _ _ _))
  have atZero (v : List B) : Reset.atHead 0 (word blank v) = Tape.loaded blank v := by
    simp [Reset.atHead, word, Tape.loaded, Tape.absolute]
  have blankAt : Reset.atHead 0 (fun _ : ℤ => blank) = Tape.loaded blank [] := by
    suffices word blank [] = fun _ : ℤ => blank by rw [← this, atZero]
    funext p
    cases p <;> simp [word,Tape.loaded,Tape.absolute]
  refine ⟨?_, rfl⟩
  convert trace using 1 <;> first | simp [cfg, f, out, atZero, blankAt] | ring

end CommonAlphabet.Expand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-tape fixed-width decoder

Each scan reads a complete code block from tape `false` and advances once per
cell. A decoded bit is written on tape `true`. After the terminal block, the
contiguous output bits guide the return of both physical heads to the origin.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM

variable {A B : Type} (c : Code A)

variable (digit : B → Option Bool) (decode : A → Option Bool) (bit : Bool → B)
    (isBlank : B → Bool)

local notation "M" => rule c digit decode bit isBlank

private theorem writeStep {q q' : Phase c.width} {f g : ℤ → B} {p h : ℤ}
    (v : B) (s d : Move)
    (hh : ∀ a : Bool → B, a false = f p → a true = g h →
      M q a = some (q',ops (a false,s) (v,d))) :
    advance M (config q f g p h) =
      some (config q' f (Function.update g h v) (p+s.shift) (h+d.shift)) := by
  let a (i : Bool) := ((tapes f g p h) i).view 0
  have hs : a false = f p := by simp [a,tapes,Reset.atHead]
  have hd : a true = g h := by simp [a,tapes,Reset.atHead]
  change (M q a).map _ = _
  rw [hh a hs hd]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  funext i
  cases i
  · simpa [config,tapes,ops,hs,Function.update_eq_self] using
      Reset.atHead_apply p f (a false) s
  · exact Reset.atHead_apply h g v d

private theorem moveStep {q q' : Phase c.width} {f g : ℤ → B} {p h : ℤ}
    (s d : Move)
    (hh : ∀ a : Bool → B, a false = f p → a true = g h →
      M q a = some (q',ops (a false,s) (a true,d))) :
    advance M (config q f g p h) = some (config q' f g (p+s.shift) (h+d.shift)) := by
  simpa only [Function.update_eq_self] using writeStep c digit decode bit isBlank (q := q) (q' := q')
    (p := p) (h := h) (f := f) (g := g) (g h) s d
    (by intro a hx hy; rw [← hy]; exact hh a hx hy)

private theorem walk {γ : Type} {step : γ → Option γ} (n : ℕ) (x : ℕ → γ)
    (next : ∀ j, j < n → step (x j) = some (x (j+1))) : Trace step (x 0) n (x n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact (ih (fun j hj => next j (by omega))).trans (.single (next n (by omega)))

private theorem buf_update (word : Letters c.width) (j : Fin c.width) :
    Function.update (buf c word j.val) j (word j) = buf c word (j.val+1) := by
  funext d
  by_cases hd : d = j
  · subst d; simp [buf]
  · have hn : d.val ≠ j.val := fun e => hd (Fin.ext e)
    have hl : d.val < j.val + 1 ↔ d.val < j.val := by omega
    simp [buf,Function.update_of_ne hd,hl]

/-- One scan reads all the digits and enters the output phase carrying the decoded bit. -/
theorem readBlock (f g : ℤ → B) (p h : ℤ) (word : Letters c.width)
    (read : ∀ j : Fin c.width, digit (f (p + j.val)) = word j) :
    Trace (advance M) (config (start c) f g p h) c.width
      (config (.emit (decode (c.dec word))) f g (p+c.width) h) := by
  let inner (d : Fin c.width) := Phase.scan (buf c word d.val) d
  let emitState := Phase.emit (w := c.width) (decode (c.dec word))
  let x (j : ℕ) := config (atIndex c.width inner emitState j) f g (p+j) h
  have step (j : ℕ) (hj : j < c.width) : advance M (x j) = some (x (j+1)) := by
    let d : Fin c.width := ⟨j,hj⟩
    have full : buf c word c.width = word := by funext v; simp [buf,v.isLt]
    have instr : ∀ a : Bool → B, a false = f (p+j) → a true = g h →
        M (inner d) a = some (atIndex c.width inner emitState (j+1),
          ops (a false,.right) (a true,.stay)) := by
      intro a ha _
      have hd : digit (f (p+j)) = word d := read d
      simp only [rule,inner,ha,hd,buf_update]
      by_cases hn : j+1 < c.width
      · simp [atIndex,d,hn]
      · have he : j+1 = c.width := by omega
        simp [atIndex,d,he,full,emitState]
    simpa [x,atIndex,hj,d,Move.shift,add_assoc] using
      moveStep c digit decode bit isBlank .right .stay instr
  have hist := walk c.width x step
  have empty : buf c word 0 = fun _ => none := by funext d; simp [buf]
  simpa [x,inner,emitState,atIndex,c.pos,empty,start,first] using hist

/-- The counted inverse sweep moves only the encoded source head. -/
theorem backBlock (f g : ℤ → B) (p h : ℤ) :
    Trace (advance M) (config (.back (first c)) f g (p+c.width) h) c.width
      (config .prev f g p h) := by
  let x (j : ℕ) := config (atIndex c.width .back .prev j) f g (p+c.width-j) h
  have step (j : ℕ) (hj : j < c.width) : advance M (x j) = some (x (j+1)) := by
    let d : Fin c.width := ⟨j,hj⟩
    have hist := moveStep c digit decode bit isBlank (q := .back d)
      (q' := atIndex c.width .back .prev (j+1)) (f := f) (g := g)
      (p := p+c.width-j) (h := h) .left .stay (by intro a _ _; rfl)
    have hp : p+c.width-j+Move.left.shift = p+c.width-(j+1:ℕ) := by simp [Move.shift]; omega
    rw [hp] at hist
    simpa [x,atIndex,hj,d,Move.shift] using hist
  simpa [x,atIndex,first,c.pos] using walk c.width x step

theorem emitBit (f g : ℤ → B) (p h : ℤ) (b : Bool) :
    advance M (config (.emit (some b)) f g p h) =
      some (config (start c) f (Function.update g h (bit b)) p (h+1)) := by
  simpa [Move.shift] using writeStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .emit (some b)) (q' := start c) (bit b) .stay .right
    (by intro a _ _; rfl)

theorem emitEnd (f g : ℤ → B) (p h : ℤ) :
    advance M (config (.emit none) f g p h) = some (config (.back (first c)) f g p (h-1)) := by
  simpa [Move.shift,sub_eq_add_neg] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .emit none) (q' := .back (first c)) .stay .left (by intro a _ _; rfl)

theorem prevBit (f g : ℤ → B) (p h : ℤ) (hh : isBlank (g h) = false) :
    advance M (config .prev f g p h) = some (config (.back (first c)) f g p (h-1)) := by
  simpa [Move.shift,sub_eq_add_neg] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .prev) (q' := .back (first c)) .stay .left
    (by intro a _ hd; simp [rule,hd,hh])

theorem prevEnd (f g : ℤ → B) (p h : ℤ) (hh : isBlank (g h) = true) :
    advance M (config .prev f g p h) = some (config .done f g p (h+1)) := by
  simpa [Move.shift] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .prev) (q' := .done) .stay .right
    (by intro a _ hd; simp [rule,hd,hh])

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLoaded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Whole-tape semantics of fixed-width symbol blocks

Absolute integer coordinates split into a source address and a physical
offset. A blank-preserving code agrees on both infinite blank tails of a
loaded tape as well as on the finite interval containing its data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Code

open IntegerMultiplication

variable {A : Type} (c : Code A)

theorem block_coordinate (z : ℤ) :
    z / (c.width : ℤ) * c.width + ((c.offset z).val : ℤ) = z := by
  have hw : 0 < (c.width : ℤ) := by exact_mod_cast c.pos
  rw [offset, Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne'), Int.ediv_mul_add_emod]

private theorem absolute_loaded_nat {B : Type} (blank : B) (xs : List B) (n : ℕ) :
    (TM.Tape.loaded blank xs).absolute (n : ℤ) = xs[n]?.getD blank := by
  simp [TM.Tape.loaded, TM.Tape.absolute]

private theorem absolute_loaded_neg {B : Type} (blank : B) (xs : List B) (z : ℤ) (hz : z < 0) :
    (TM.Tape.loaded blank xs).absolute z = blank := by
  cases z with
  | ofNat n => exact False.elim ((Int.not_lt.mpr (Int.natCast_nonneg n)) hz)
  | negSucc => rfl

/-- One cell of a loaded physical tape represents the corresponding block
digit of the loaded source tape, even outside the input interval. -/
theorem loaded_absolute_block (blank : A) (hb : c.enc blank = fun _ => none)
    (xs : List A) (q : ℤ) (j : Fin c.width) :
    (TM.Tape.loaded none (c.encodeList xs)).absolute (q * c.width + j.val) =
      c.enc ((TM.Tape.loaded blank xs).absolute q) j := by
  cases q with
  | ofNat n =>
    change (TM.Tape.loaded _ _).absolute ((n : ℤ) * (c.width : ℤ) + j.val) =
      c.enc ((TM.Tape.loaded blank xs).absolute (n : ℤ)) j
    rw [← Nat.cast_mul, ← Nat.cast_add, absolute_loaded_nat, absolute_loaded_nat]
    by_cases hn : n < xs.length
    · rw [c.getElem?_encodeList xs n hn, List.getElem?_eq_getElem hn]
      rfl
    · have hge : xs.length ≤ n := Nat.le_of_not_gt hn
      have hl : (c.encodeList xs).length ≤ n * c.width + j.val := by
        rw [c.length_encodeList]
        exact (Nat.mul_le_mul_right _ hge).trans (Nat.le_add_right ..)
      rw [List.getElem?_eq_none hl, List.getElem?_eq_none hge]
      exact (congrFun hb j).symm
  | negSucc n =>
    have hq : Int.negSucc n ≤ -1 := by omega
    have hw : 0 ≤ (c.width : ℤ) := by positivity
    have hj : (j.val : ℤ) < c.width := by exact_mod_cast j.isLt
    have hz : Int.negSucc n * c.width + j.val < 0 := by
      have hm := mul_le_mul_of_nonneg_right hq hw
      linarith
    rw [absolute_loaded_neg _ _ _ hz, absolute_loaded_neg _ _ _ (Int.negSucc_lt_zero n), hb]

/-- Equivalent absolute-coordinate form of the block representation. -/
theorem loaded_absolute (blank : A) (hb : c.enc blank = fun _ => none)
    (xs : List A) (z : ℤ) :
    (TM.Tape.loaded none (c.encodeList xs)).absolute z =
      c.enc ((TM.Tape.loaded blank xs).absolute (z / (c.width : ℤ))) (c.offset z) := by
  simpa only [c.block_coordinate z] using
    c.loaded_absolute_block blank hb xs (z / (c.width : ℤ)) (c.offset z)

/-- The aligned heads and the contents of the two fully loaded tapes agree. -/
theorem represents_loaded (blank : A) (hb : c.enc blank = fun _ => none) (xs : List A) :
    Represents c (TM.Tape.loaded none (c.encodeList xs)) (TM.Tape.loaded blank xs) :=
  ⟨by simp [TM.Tape.loaded], c.loaded_absolute_block blank hb xs⟩

/-- Exact output including all the physical blanks follows from the virtual
whole-output property and the representation of the destination tape. -/
theorem whole_of_represents (blank : A) (hb : c.enc blank = fun _ => none)
    {xs : List A} {T : TM.Tape A} {S : TM.Tape (Option Bool)}
    (ht : TM.whole blank xs T) (hs : Represents c S T) :
    TM.whole none (c.encodeList xs) S := by
  funext z
  have h := hs.2 (z / c.width) (c.offset z)
  rw [c.block_coordinate, congrFun ht] at h
  exact h.trans (c.loaded_absolute blank hb xs z).symm

end CommonAlphabet.Code

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the successful tentative product to the literal output tape

The source has frontier and origin marks. Its head first finds the left frontier,
then the original zero position. From there both heads move to the right once per
decoded product bit. Other work tapes stay still. The dedicated output tape
starts blank and ends with the exact bit string at addresses starting at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Copy

open IntegerMultiplication TM

variable {A I : Type} [DecidableEq I]

theorem written_zero (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z 0 = fun _ => blank := by
  funext p
  cases p <;> simp [written, rendering, Tape.absolute, Tape.loaded]

theorem written_succ (blank : A) (bit : Bool → A) (z : List Bool) (k : ℕ) (hk : k < z.length) :
    Function.update (written blank bit z k) (k:ℤ) (bit z[k]) = written blank bit z (k+1) := by
  funext p
  by_cases he : p = k
  · subst p
    simp [written, rendering, Tape.absolute, Tape.loaded, Function.update, List.getElem?_eq_getElem hk]
  · by_cases hl : p < k
    · simp [written, Function.update, he, hl, show p ≤ (k : ℤ) by omega]
    · simp [written, Function.update, he, hl, show ¬p ≤ (k : ℤ) by omega]

theorem written_all (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z z.length = rendering blank bit z := by
  funext p
  by_cases hl : p < z.length
  · simp [written,hl]
  · have hp := (Nat.cast_nonneg z.length : (0:ℤ) ≤ z.length)
    lift p to ℕ using (by omega)
    simp [written, hl, rendering, Tape.absolute, Tape.loaded,
      List.getElem?_eq_none (by omega : z.length ≤ p)]

end Uniform.Copy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOCompact
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact time and tape contents of output compaction

A complete blank code block terminates the forward pass. The return pass
counts the contiguous literal output bits, moving the encoded head back by
one block for each bit and for the terminating block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM
open NearSquareRoot.Uniform

variable {A B : Type} (c : Code A) (digit : B → Option Bool) (decode : A → Option Bool)
    (bit : Bool → B) (isBlank : B → Bool) (blank : B)

local notation "M" => rule c digit decode bit isBlank

private theorem address_succ (k : ℕ) :
    address c (k+1) = address c k + c.width := by simp [address,add_mul]

private theorem emits (z : List Bool) (f : ℤ → B)
    (read : ∀ j : ℕ, decode (c.dec (fun d => digit (f (address c j + d.val)))) = z[j]?) :
    ∀ k ≤ z.length, Trace (advance M) (config (start c) f (fun _ => blank) 0 0)
      ((c.width+1)*k) (config (start c) f (Copy.written blank bit z k) (address c k) k) := by
  intro k hk
  induction k with
  | zero => simpa [Copy.written_zero,address] using
      (Trace.nil (step := advance M) (config (start c) f (fun _ => blank) 0 0))
  | succ k ih =>
    have hl : k < z.length := by omega
    let g := Copy.written blank bit z k
    have scan := readBlock c digit decode bit isBlank f g (address c k) k
      (fun d => digit (f (address c k + d.val))) (fun _ => rfl)
    rw [read k, List.getElem?_eq_getElem hl] at scan
    have put := emitBit c digit decode bit isBlank f g (address c k+c.width) k z[k]
    rw [show Function.update g (k:ℤ) (bit z[k]) = Copy.written blank bit z (k+1) from
      Copy.written_succ blank bit z k hl] at put
    have both := (ih (by omega)).trans (scan.trans (.single put))
    simpa only [Nat.mul_succ,address_succ,Nat.cast_add_one] using both

private theorem returns (z : List Bool) (f : ℤ → B)
    (hb : isBlank blank = true) (hbit : ∀ b, isBlank (bit b) = false) :
    ∀ k ≤ z.length, Trace (advance M)
      (config (.back (first c)) f (Copy.rendering blank bit z) (address c k+c.width) ((k:ℤ)-1))
      ((c.width+1)*(k+1)) (config .done f (Copy.rendering blank bit z) 0 0) := by
  intro k hk
  let g := Copy.rendering blank bit z
  induction k with
  | zero =>
    have scan := backBlock c digit decode bit isBlank f g 0 (-1)
    have turn := prevEnd c digit decode bit isBlank f g 0 (-1)
      (by exact hb)
    simpa [address] using scan.trans (.single turn)
  | succ k ih =>
    have hl : k < z.length := by omega
    have byte : isBlank (g (k:ℤ)) = false := by
      simpa [g,Copy.rendering,Tape.loaded,Tape.absolute,List.getElem?_eq_getElem hl] using hbit z[k]
    have scan := backBlock c digit decode bit isBlank f g (address c (k+1)) k
    have turn := prevBit c digit decode bit isBlank f g (address c (k+1)) k byte
    have rest := ih (by omega)
    rw [← address_succ] at rest
    have both := (scan.trans (.single turn)).trans rest
    simpa [Nat.mul_succ,add_comm (c.width+1),Nat.cast_add_one] using both

/-- Read the complete string and its end block, and return both heads to zero
without modifying the encoded source. No bit value indicates the end. -/
theorem run (z : List Bool) (f : ℤ → B) (hb : isBlank blank = true)
    (hbit : ∀ b, isBlank (bit b) = false)
    (read : ∀ j : ℕ, decode (c.dec (fun d => digit (f ((j:ℤ)*c.width + d.val)))) = z[j]?) :
    Trace (advance M) (config (start c) f (fun _ => blank) 0 0)
      (2*((c.width+1)*(z.length+1))) (config .done f (Copy.rendering blank bit z) 0 0) ∧
      advance M (config .done f (Copy.rendering blank bit z) 0 0) = none := by
  have all := emits c digit decode bit isBlank blank z f read z.length le_rfl
  rw [Copy.written_all] at all
  let g := Copy.rendering blank bit z
  have scan := readBlock c digit decode bit isBlank f g (address c z.length) z.length
    (fun d => digit (f (address c z.length + d.val))) (fun _ => rfl)
  rw [show decode (c.dec (fun d => digit (f (address c z.length + d.val)))) = none by
    simpa [address] using read z.length] at scan
  have endStep := emitEnd c digit decode bit isBlank f g (address c z.length+c.width) z.length
  have back := returns c digit decode bit isBlank blank z f hb hbit z.length le_rfl
  refine ⟨?_,rfl⟩
  convert ((all.trans scan).trans (.single endStep)).trans back using 1
  all_goals try with_reducible_and_instances rfl
  ring

private theorem map_loaded {D : Type} (emb : D → B) (base : D) (xs : List D) (p : ℤ) :
    (Tape.loaded (emb base) (xs.map emb)).absolute p =
      emb ((Tape.loaded base xs).absolute p) := by
  cases p with
  | ofNat k =>
    simp only [Tape.loaded,Tape.absolute,sub_zero,List.getElem?_map]
    cases xs[k]? <;> rfl
  | negSucc => rfl

/-- Whole encoded candidate output supplies the per-block decoding condition
even when the first output bits are zero or the word is empty. -/
theorem read_encoded (emb : Option Bool → B) (digit_emb : ∀ d, digit (emb d) = d)
    (srcBlank : A) (srcBit : Bool → A) (hblank : c.enc srcBlank = fun _ => none)
    (decodeBlank : decode srcBlank = none) (decodeBit : ∀ b, decode (srcBit b) = some b)
    (z : List Bool) (f : ℤ → B)
    (raw : f = (Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)).absolute)
    (j : ℕ) :
    decode (c.dec (fun d => digit (f ((j:ℤ)*c.width + d.val)))) = z[j]? := by
  have codes : (fun d : Fin c.width => digit (f ((j:ℤ)*c.width + d.val))) =
      c.enc ((Tape.loaded srcBlank (z.map srcBit)).absolute j) := by
    funext d
    rw [raw,map_loaded,digit_emb,c.loaded_absolute_block srcBlank hblank]
  rw [codes,c.decode_encode]
  simp only [Tape.loaded,Tape.absolute,sub_zero,List.getElem?_map]
  cases z[j]? <;> simp [decodeBlank,decodeBit]

/-- Canonical invocation over two physical tapes, both with their heads at the
origin. Tape `false` holds the encoded word; tape `true` holds the literal bits. -/
theorem run_encoded (emb : Option Bool → B) (digit_emb : ∀ d, digit (emb d) = d)
    (srcBlank : A) (srcBit : Bool → A) (hblank : c.enc srcBlank = fun _ => none)
    (decodeBlank : decode srcBlank = none) (decodeBit : ∀ b, decode (srcBit b) = some b)
    (hb : isBlank blank = true) (hbit : ∀ b, isBlank (bit b) = false) (z : List Bool) :
    let src := Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)
    let input : Bool → Tape B := fun i => if i then Tape.loaded blank [] else src
    let output : Bool → Tape B := fun i => if i then Tape.loaded blank (z.map bit) else src
    Trace (advance M) ⟨start c,input⟩ (2*((c.width+1)*(z.length+1))) ⟨.done,output⟩ ∧
      advance M ⟨.done,output⟩ = none := by
  let src := Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)
  have hist := run c digit decode bit isBlank blank z src.absolute hb hbit
    (read_encoded c digit decode emb digit_emb srcBlank srcBit hblank decodeBlank decodeBit z _ rfl)
  have loaded_at {D : Type} (d : D) (xs : List D) :
      Reset.atHead 0 (Tape.loaded d xs).absolute = Tape.loaded d xs := by
    simp [Reset.atHead,Tape.absolute,Tape.loaded]
  have clean : Reset.atHead 0 (fun _ : ℤ => blank) = Tape.loaded blank [] := by
    unfold Reset.atHead Tape.loaded
    congr 1
    funext x
    cases x <;> simp
  have inputT : tapes src.absolute (fun _ => blank) 0 0 =
      (fun i : Bool => if i then Tape.loaded blank [] else src) := by
    funext i
    cases i <;> simp [tapes,src,loaded_at,clean]
  have outputT : tapes src.absolute (Copy.rendering blank bit z) 0 0 =
      (fun i : Bool => if i then Tape.loaded blank (z.map bit) else src) := by
    funext i
    cases i
    · exact loaded_at _ _
    · exact loaded_at _ _
  simpa only [config,inputT,outputT] using hist

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a machine to a common set of physical tapes

Every extra head stays still and preserves the symbol under it. Thus embedding the old
tape indices preserves the exact step count. Each additional head contributes just its
initial position to the visited-cell count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonTapes

open IntegerMultiplication TM
variable {A Q I J : Type} (e : I ↪ J)

theorem extend_off {B : Type} (f : I → B) (other : J → B) (j : J) (h : ¬ ∃ i, e i = j) :
    extend e f other j = other j := by simp [extend, h]

private theorem tape_skip (t : Tape A) : t.apply (t.view 0, .stay) = t := by
  cases t with
  | mk p v =>
    simp only [Tape.apply, Move.shift, add_zero, Tape.mk.injEq, true_and]
    funext i
    split <;> simp_all

theorem advance_config (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) :
    advance (rule e m) (config e other c) = (advance m c).map (config e other) := by
  simp only [advance, rule, config, Function.comp_def, extend_apply, Option.map_map]
  cases h : m c.pc (fun i => (c.tape i).view 0) with
  | none => rfl
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [extend_apply]
    · simp only [extend_off e _ _ _ h, tape_skip]

theorem trace (m : Rule A Q I) (other : J → Tape A) {c f : Config A Q I} {t : ℕ}
    (h : Trace (advance m) c t f) :
    Trace (advance (rule e m)) (config e other c) t (config e other f) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by rw [advance_config, h]; rfl) ih

theorem reflectTrace (m : Rule A Q I) (other : J → Tape A) {c : Config A Q I}
    {f : Config A Q J} {t : ℕ} (h : Trace (advance (rule e m)) (config e other c) t f) :
    ∃ g, Trace (advance m) c t g ∧ config e other g = f := by
  generalize eq : config e other c = x at h
  induction h generalizing c with
  | nil => exact ⟨c, .nil _, eq⟩
  | cons step _ ih =>
    rw [← eq, advance_config] at step
    cases hv : advance m c with
    | none => simp [hv] at step
    | some c' =>
      obtain ⟨g, rest, rfl⟩ := ih (c := c') (by simpa [hv] using step)
      exact ⟨g, .cons hv rest, rfl⟩

theorem visits [Fintype J] (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) (t s : ℕ)
    (h : VisitsAtMost m c t s) :
    VisitsAtMost (rule e m) (config e other c) t (s + Fintype.card J) := by
  classical
  obtain ⟨v, hv, mem⟩ := h
  let f : I × ℤ → J × ℤ := fun z => (e z.1, z.2)
  let extra : J → J × ℤ := fun j => (j, (other j).pos)
  refine ⟨v.image f ∪ Finset.univ.image extra, ?_, ?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans hv)
      (by simpa using (Finset.card_image_le (s := (Finset.univ : Finset J)) (f := extra))))
  · intro u hu x hx j
    obtain ⟨g, hg, rfl⟩ := reflectTrace e m other hx
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      apply Finset.mem_union_left
      simpa [config, f] using Finset.mem_image_of_mem f (mem u hu g hg i)
    · apply Finset.mem_union_right
      simp [config, extend_off e _ _ _ h, extra, Finset.mem_image]


/-- Preserve literal I/O at the designated heads and initialize_ every added tape blank. -/
theorem run_on_common_tapes [Fintype J] (m : Rule A Q I) (blank : A) (inp out : I)
    (start : Q) (input output : List A) (steps cells : ℕ)
    (run : ∃ (load : I → Tape A) (done : Config A Q I),
      load inp = Tape.loaded blank input ∧ (∀ i, i ≠ inp → load i = Tape.loaded blank []) ∧
      Trace (advance m) ⟨start, load⟩ steps done ∧ advance m done = none ∧
      whole blank output (done.tape out) ∧ VisitsAtMost m ⟨start, load⟩ steps cells) :
    ∃ (load : J → Tape A) (done : Config A Q J),
      load (e inp) = Tape.loaded blank input ∧
      (∀ j, j ≠ e inp → load j = Tape.loaded blank []) ∧
      Trace (advance (rule e m)) ⟨start, load⟩ steps done ∧ advance (rule e m) done = none ∧
      whole blank output (done.tape (e out)) ∧
      VisitsAtMost (rule e m) ⟨start, load⟩ steps (cells + Fintype.card J) := by
  obtain ⟨load, done, hload, hempty, hrun, hhalt, hout, hcells⟩ := run
  let other := fun _ : J => Tape.loaded blank []
  refine ⟨extend e load other, config e other done, by simpa using hload, ?_,
    trace e _ _ hrun, by simp [advance_config, hhalt], by simpa [config] using hout,
    visits e _ _ _ _ _ hcells⟩
  intro j h
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simpa using hempty i (fun he => h (congrArg e he))
  · exact extend_off e _ _ _ hj

end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective routing for the literal input and output adapters

Each route has an executable partial inverse. An operation on a tape outside
the route writes back its current symbol and leaves its head still.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM

namespace Route
variable {A Q I J D : Type} (r : Route I J)

theorem put_eq (localData : I → D) (other : J → D) :
    r.put localData other = CommonTapes.extend r.index localData other := by
  funext j
  cases h : r.localIndex j with
  | none =>
    rw [CommonTapes.extend_off]
    · simp [put,h]
    · rintro ⟨i,hi⟩
      have := (r.exactIndex i j).mpr hi
      simp [h] at this
  | some i =>
    obtain rfl := (r.exactIndex i j).mp h
    simp [put,h]

theorem rule_eq (m : Rule A Q I) : r.rule m = CommonTapes.rule r.index m := by
  funext q read
  simp [rule,CommonTapes.rule,put_eq]

theorem lift (m : Rule A Q I) (other : J → Tape A)
    {q q' : Q} {s u : I → Tape A} {n cells : ℕ}
    (run : Trace (advance m) ⟨q,s⟩ n ⟨q',u⟩) (halt : advance m ⟨q',u⟩ = none)
    [Fintype J] (space : VisitsAtMost m ⟨q,s⟩ n cells) :
    Trace (advance (r.rule m)) ⟨q,r.put s other⟩ n ⟨q',r.put u other⟩ ∧
      advance (r.rule m) ⟨q',r.put u other⟩ = none ∧
      VisitsAtMost (r.rule m) ⟨q,r.put s other⟩ n (cells + Fintype.card J) := by
  rw [rule_eq,put_eq,put_eq]
  exact ⟨CommonTapes.trace _ _ _ run, (CommonTapes.advance_config _ _ _ _).trans
    (by rw [halt]), CommonTapes.visits _ _ _ _ _ _ space⟩

end Route

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem core_store {D : Type} (input output : D) (s t : I → D) :
    (coreRoute I).put t (store input output s) = store input output t := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · rfl

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetMotion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Alignment and rewind of the simulated heads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A) (m : TM.Rule A Q I)

/-- Rewriting the scanned symbols and moving for a whole block preserves each tape's contents. -/
private theorem hold_sweep (stage : Fin c.width → PC A Q I c.width)
    (done : PC A Q I c.width) (moves : I → TM.Move) (S : I → TM.Tape (Option Bool))
    (transition : ∀ j a, rule c m (stage j) a =
      some (atIndex c.width stage done (j.val+1), hold a moves)) :
    ∃ T, Trace (TM.advance (rule c m)) ⟨stage (first c), S⟩ c.width ⟨done, T⟩ ∧
      ∀ i, (T i).absolute = (S i).absolute ∧ (T i).pos = (S i).pos + c.width * (moves i).shift := by
  apply sweepAt c.pos (rule c m) stage done
    (fun n T => ∀ i, (T i).absolute = (S i).absolute ∧
      (T i).pos = (S i).pos + n * (moves i).shift) S
  · simp
  · intro j T hT
    refine ⟨fun i => (T i).apply ((T i).view 0, moves i), ?_, ?_⟩
    · simp [TM.advance, transition, hold]
    · intro i
      refine ⟨(funext fun p => idleWrite (T i) (moves i) p).trans (hT i).1, ?_⟩
      change (T i).pos + (moves i).shift = _
      rw [(hT i).2, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- After writing a block, the two alignment sweeps move each tape to the first bit of
the block selected by its virtual head movement. -/
theorem align_run (q : Q) (op : I → A × TM.Move) (T : I → TM.Tape A)
    (S : I → TM.Tape (Option Bool)) (h : ∀ i, (S i).pos = (T i).pos * c.width + c.width) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.work q op .align₁ (first c), S⟩ (2*c.width)
        ⟨readStart c q, S'⟩ ∧
      ∀ i, (S' i).absolute = (S i).absolute ∧
        (S' i).pos = (T i).pos * c.width + (op i).2.shift * c.width := by
  obtain ⟨U,run₁,hU⟩ := hold_sweep c m (.work q op .align₁) (.work q op .align₂ (first c))
    (fun i => turn₁ (op i).2) S (fun _ _ => rfl)
  obtain ⟨V,run₂,hV⟩ := hold_sweep c m (.work q op .align₂) (readStart c q)
    (fun i => turn₂ (op i).2) U (fun _ _ => rfl)
  refine ⟨V, by simpa [two_mul] using run₁.trans run₂, fun i => ⟨(hV i).1.trans (hU i).1, ?_⟩⟩
  rw [(hV i).2, (hU i).2, h i, ← aligned (op i).2]
  ring

/-- After reading a block, the rewind restores the heads to its first bit. -/
theorem rewind_run (q : Q) (cached : I → A) (S : I → TM.Tape (Option Bool)) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.rewind q cached (first c), S⟩ c.width
        ⟨.ready q cached, S'⟩ ∧
      ∀ i, (S' i).absolute = (S i).absolute ∧ (S' i).pos = (S i).pos - c.width := by
  obtain ⟨T,run,hT⟩ := hold_sweep c m (.rewind q cached) (.ready q cached) (fun _ => .left)
    S (fun _ _ => rfl)
  refine ⟨T,run,fun i => ⟨(hT i).1, ?_⟩⟩
  simpa [TM.Move.shift, sub_eq_add_neg] using (hT i).2

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a fixed-width code block

Each physical transition reads one cell on every tape, stores that column in
the finite control, and moves right. After exactly one block, decoding the
buffer supplies all symbols under the source heads. The entire sweep leaves
the tape contents unchanged.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A)

private theorem stash_bufferAt (T : I → TM.Tape A) (j : Fin c.width) (bits : I → Option Bool)
    (h : ∀ i, bits i = c.enc ((T i).view 0) j) :
    stash (bufferAt c T j.val) j bits = bufferAt c T (j.val+1) := by
  funext i d
  by_cases hd : d = j
  · subst d
    simp [stash, bufferAt, h]
  · have hval : d.val ≠ j.val := fun hh => hd (Fin.ext hh)
    have he : d.val < j.val + 1 ↔ d.val < j.val := by omega
    simp [stash, bufferAt, Function.update_of_ne hd, he]

private theorem decode_full (T : I → TM.Tape A) :
    (fun i => c.dec (bufferAt c T c.width i)) = fun i => (T i).view 0 := by
  funext i
  have hf : bufferAt c T c.width i = c.enc ((T i).view 0) := by
    funext d
    simp [bufferAt, d.isLt]
  rw [hf, c.decode_encode]

/-- Read the aligned source symbols in exactly one block of physical steps. -/
theorem readSweep (m : TM.Rule A Q I) (q : Q)
    (S : I → TM.Tape (Option Bool)) (T : I → TM.Tape A) (h : ∀ i, Represents c (S i) (T i)) :
    ∃ U, Trace (TM.advance (rule c m)) ⟨readStart c q,S⟩ c.width
        ⟨.rewind q (fun i => (T i).view 0) (first c),U⟩ ∧
      (∀ i, SameCells c (U i) (T i)) ∧
      (∀ i, (U i).pos = (T i).pos * c.width + c.width) ∧
      (∀ i, (U i).absolute = (S i).absolute) := by
  let stage (j : Fin c.width) : PC A Q I c.width := .readBlock q (bufferAt c T j.val) j
  let done : PC A Q I c.width := .rewind q (fun i => (T i).view 0) (first c)
  let Inv (j : ℕ) (U : I → TM.Tape (Option Bool)) :=
    (∀ i, (U i).pos = (T i).pos * c.width + j) ∧ (∀ i, (U i).absolute = (S i).absolute)
  have init : Inv 0 S := ⟨fun i => by simpa using (h i).1, fun _ => rfl⟩
  have step (j : Fin c.width) (U) (hj : Inv j.val U) :
      ∃ U', TM.advance (rule c m) ⟨stage j,U⟩ =
        some ⟨atIndex c.width stage done (j.val+1),U'⟩ ∧ Inv (j.val+1) U' := by
    let rd (i : I) := (U i).view 0
    let U' (i : I) := (U i).apply (rd i, .right)
    have read (i : I) : rd i = c.enc ((T i).view 0) j := by
      change (U i).view 0 = _
      rw [← tape_read (U i), hj.1 i, hj.2 i, (h i).2 (T i).pos j, tape_read]
    have buf := stash_bufferAt c T j rd read
    have targets :
        atIndex c.width (.readBlock q (bufferAt c T (j.val+1)))
          (.rewind q (fun i => c.dec (bufferAt c T (j.val+1) i)) (first c)) (j.val+1) =
            atIndex c.width stage done (j.val+1) := by
      by_cases hn : j.val + 1 < c.width
      · simp [atIndex, stage, hn]
      · have hw : j.val + 1 = c.width := by have := j.isLt; omega
        simp [atIndex, hw, done, decode_full c T]
    refine ⟨U', ?_, ?_, ?_⟩
    · change some (TM.Config.mk
        (atIndex (R := PC A Q I c.width) c.width
          (.readBlock q (stash (bufferAt c T j.val) j rd))
          (.rewind q (fun i => c.dec (stash (bufferAt c T j.val) j rd i)) (first c))
          (j.val + 1)) U') = _
      rw [buf, targets]
    · intro i
      change (U i).pos + 1 = _
      rw [hj.1 i, Nat.cast_add_one, add_assoc]
    · intro i
      funext z
      exact (idleWrite (U i) .right z).trans (congrFun (hj.2 i) z)
  obtain ⟨U, run, hu⟩ := sweepAt c.pos (rule c m) stage done Inv S init step
  have hs : stage ⟨0,c.pos⟩ = readStart c q := by
    have e : bufferAt c T 0 = emptyBuffer (I := I) c := by funext i d; simp [bufferAt,emptyBuffer]
    simp [stage, readStart, first, e]
  refine ⟨U, hs ▸ run, ?_, hu.1, hu.2⟩
  intro i p d
  rw [hu.2 i]
  exact (h i).2 p d

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Visited cells of a fixed-width tape serialization

A code of width `w` represents logical address `p` at physical address
`p * w` on the same tape. The simulator may leave this block during a
microprogram. We cover every visited logical cell by one physical interval
large enough for a complete microprogram, independently of the total number
of simulated steps.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication

variable {A B Q R I : Type}
  {m : TM.Rule A Q I} {machine : TM.Rule B R I}
  {x : TM.Config A Q I} {start : TM.Config B R I} {n steps cells : ℕ}

/-- Expand the finite set of visited logical cells by a fixed physical
radius. Different logical cells' intervals may overlap. -/
theorem visitsAtMost_of_scaled_neighborhoods (width radius : ℕ)
    (space : VisitsAtMost m x n cells)
    (locality : ∀ t ≤ steps, ∀ y, Trace (TM.advance machine) start t y → ∀ i : I,
      ∃ p : ℤ, (i,p) ∈ visitedCells m x n ∧
        p * width - radius ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ p * width + radius) :
    VisitsAtMost machine start steps ((2 * radius + 1) * cells) := by
  classical
  obtain ⟨cover,hcard,hcover⟩ := space
  let neighborhood (p : I × ℤ) : Finset (I × ℤ) :=
    (Finset.Icc (p.2 * width - radius) (p.2 * width + radius)).map (Function.Embedding.sectR p.1 ℤ)
  have count (p : I × ℤ) : (neighborhood p).card = 2 * radius + 1 := by
    simp only [neighborhood, Finset.card_map, Int.card_Icc]
    omega
  refine ⟨cover.biUnion neighborhood, ?_, ?_⟩
  · calc
      _ ≤ ∑ p ∈ cover, (neighborhood p).card := Finset.card_biUnion_le
      _ = (2*radius+1) * cover.card := by simp [count, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  · intro t ht y hy i
    obtain ⟨p,hp,lo,hi⟩ := locality t ht y hy i
    obtain ⟨k,hk,z,hz,hpos⟩ := hp
    have hc := hcover k hk z hz i
    change (z.tape i).pos = p at hpos
    rw [hpos] at hc
    exact Finset.mem_biUnion.mpr ⟨(i,p), hc, Finset.mem_map.mpr
      ⟨(y.tape i).pos, Finset.mem_Icc.mpr ⟨lo,hi⟩, rfl⟩⟩

private theorem checkpoint_before (clock : ℕ → ℕ) (radius n t : ℕ)
    (hg : ∀ k < n, clock (k+1) ≤ clock k + radius)
    (h0 : clock 0 ≤ t) (hstop : t ≤ clock n) :
    ∃ k ≤ n, clock k ≤ t ∧ t - clock k ≤ radius := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0, by omega⟩
  | succ n ih =>
    by_cases ht : t ≤ clock n
    · obtain ⟨k,hk,hle,hbound⟩ := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)) ht
      exact ⟨k, Nat.le_succ_of_le hk, hle, hbound⟩
    · have := hg n (Nat.lt_succ_self _)
      exact ⟨n, Nat.le_succ _, by omega, by omega⟩

/-- At each checkpoint the physical and logical head positions agree after
scaling by `width`. This includes a potentially nonempty initialization
phase preceding checkpoint zero. All of its visited cells are charged. -/
theorem visitsAtMost_of_clocked_simulation (width radius : ℕ) (clock : ℕ → ℕ)
    (space : VisitsAtMost m x n cells)
    (initial : clock 0 ≤ radius)
    (between : ∀ k < n, clock (k+1) ≤ clock k + radius)
    (aligned : ∀ k ≤ n, ∃ old current,
      Trace (TM.advance m) x k old ∧ Trace (TM.advance machine) start (clock k) current ∧
      ∀ i : I, (current.tape i).pos = (old.tape i).pos * width) :
    VisitsAtMost machine start (clock n) ((2 * radius + 1) * cells) := by
  apply visitsAtMost_of_scaled_neighborhoods width radius space
  intro t ht y hy i
  by_cases h : clock 0 ≤ t
  · obtain ⟨k,hk,hle,hnear⟩ := checkpoint_before clock radius n t between h ht
    obtain ⟨old,current,ho,hc,hs⟩ := aligned k hk
    obtain ⟨mid,hm,tail⟩ := trace_split hy hle
    have he := trace_endpoint_unique hm hc
    subst mid
    obtain ⟨lo,hi⟩ := head_excursion tail i
    rw [hs i] at lo hi
    exact ⟨(old.tape i).pos, ⟨k,hk,old,ho,rfl⟩, by omega, by omega⟩
  · obtain ⟨old,current,ho,hc,hs⟩ := aligned 0 (Nat.zero_le _)
    obtain ⟨mid,hm,tail⟩ := trace_split hc (by omega : t ≤ clock 0)
    have he := trace_endpoint_unique hm hy
    subst mid
    obtain ⟨lo,hi⟩ := head_excursion tail i
    rw [hs i] at lo hi
    exact ⟨(old.tape i).pos, ⟨0,Nat.zero_le _,old,ho,rfl⟩, by omega, by omega⟩

/-- Distinct visited cells for the block serializer whose initial scan takes
at most `2 * width` transitions and whose microprogram takes at most
`1 + 5 * width` transitions per source step. -/
theorem visitsAtMost_of_checkpoints (width : ℕ) (clock : ℕ → ℕ)
    (space : VisitsAtMost m x n cells)
    (initial : clock 0 ≤ 2 * width)
    (between : ∀ k < n, clock (k+1) ≤ clock k + (1 + 5 * width))
    (aligned : ∀ k ≤ n, ∃ old current,
      Trace (TM.advance m) x k old ∧ Trace (TM.advance machine) start (clock k) current ∧
      ∀ i : I, (current.tape i).pos = (old.tape i).pos * width) :
    VisitsAtMost machine start (clock n) ((2 * (1 + 5 * width) + 1) * cells) :=
  visitsAtMost_of_clocked_simulation width (1 + 5 * width) clock space (by omega) between aligned

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetWrite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Writing all serialized blocks in one physical sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

theorem writeSweep (c : Code A) (m : TM.Rule A Q I) (q : Q) (op : I → A × TM.Move)
    (T : I → TM.Tape A) (S : I → TM.Tape (Option Bool))
    (repr : ∀ i, Represents c (S i) (T i)) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.work q op .write (first c),S⟩ c.width
        ⟨.work q op .align₁ (first c),S'⟩ ∧
      (∀ i, SameCells c (S' i) ((T i).apply (op i))) ∧
      (∀ i, (S' i).pos = (T i).pos * c.width + c.width) := by
  let inv (r : ℕ) (Z : I → TM.Tape (Option Bool)) :=
    (∀ i, Written c (Z i) (T i) (op i).1 r) ∧
    (∀ i, (Z i).pos = (T i).pos * c.width + r)
  have h₀ : inv 0 S := ⟨fun i => written_zero _ (repr i).2 _, fun i => by simpa using (repr i).1⟩
  obtain ⟨S', run, hw, hp⟩ := sweepAt c.pos (rule c m) (.work q op .write)
    (.work q op .align₁ (first c)) inv S h₀ fun j Z ⟨hw, hp⟩ => by
      let Z' (i : I) := (Z i).apply (c.enc (op i).1 j, .right)
      refine ⟨Z', rfl, fun i => written_succ c j (hw i) (hp i), fun i => ?_⟩
      change (Z i).pos + 1 = _
      rw [hp]
      push_cast
      ring
  exact ⟨S', run, fun i => written_full c (hw i) (op i).2, hp⟩

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact physical trace of a block-serialized multitape machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A) (m : TM.Rule A Q I)

/-- Read every block and rewind, charging the initialization of the symbol cache. -/
theorem initializeCache (x : TM.Config A Q I) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (initial c x S) (2*c.width) (boundary c x S') ∧
      ∀ i, Represents c (S' i) (x.tape i) := by
  obtain ⟨R, read, cells, pos, _⟩ := readSweep c m x.pc S x.tape repr
  obtain ⟨S', rewind, endT⟩ := rewind_run c m x.pc _ R
  refine ⟨S', by simpa only [two_mul, initial, boundary] using read.trans rewind, fun i => ⟨?_, fun p d => ?_⟩⟩
  · rw [(endT i).2, pos, add_sub_cancel_right]
  · rw [(endT i).1]
    exact cells i p d

/-- One source transition, including writing its new symbols, aligning the independent
heads, reading the new blocks, and rewinding to the new instruction boundary. -/
theorem simulate_one {x y : TM.Config A Q I} (step : TM.advance m x = some y)
    (S : PhysicalTapes I) (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (boundary c x S) (1+5*c.width) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  cases inst : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [TM.advance, inst] at step
  | some cmd =>
    obtain ⟨q,op⟩ := cmd
    simp only [TM.advance, inst, Option.map_some, Option.some.injEq] at step
    subst y
    let T := fun i => (x.tape i).apply (op i)
    let next : TM.Config A Q I := ⟨q,T⟩
    have dispatch : TM.advance (rule c m) (boundary c x S) =
        some ⟨.work q op .write (first c), S⟩ := by
      simp [TM.advance, boundary, rule, inst, hold, SM.Action.apply_stay]
    obtain ⟨U, writeRun, writeCells, writePos⟩ := writeSweep c m q op x.tape S repr
    obtain ⟨V, alignRun, alignT⟩ := align_run c m q op x.tape U writePos
    have nextRepr (i : I) : Represents c (V i) (next.tape i) := by
      constructor
      · rw [(alignT i).2]
        change _ = ((x.tape i).pos + (op i).2.shift)*c.width
        rw [add_mul]
      · intro p d
        rw [(alignT i).1]
        exact writeCells i p d
    obtain ⟨S', readRun, finish⟩ := initializeCache c m next V nextRepr
    refine ⟨S', ?_, finish⟩
    have all := (((Trace.single dispatch).trans writeRun).trans alignRun).trans readRun
    convert all using 1
    all_goals try with_reducible_and_instances rfl
    omega

theorem simulate_halt {x : TM.Config A Q I} (halt : TM.advance m x = none) (S : PhysicalTapes I) :
    TM.advance (rule c m) (boundary c x S) = none := by
  have h : m x.pc (fun i => (x.tape i).view 0) = none := by simpa [TM.advance] using halt
  simp [TM.advance, rule, boundary, h]

/-- Concatenate all microsteps from a cached instruction boundary. -/
theorem from_boundary {x y : TM.Config A Q I} {n : ℕ}
    (run : Trace (TM.advance m) x n y) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (boundary c x S) ((1+5*c.width)*n) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  induction run generalizing S with
  | nil => exact ⟨S, by simp only [Nat.mul_zero]; exact .nil _, repr⟩
  | cons step _ ih =>
    obtain ⟨R, one, hr⟩ := simulate_one c m step S repr
    obtain ⟨S', rest, hs⟩ := ih R hr
    exact ⟨S', by simpa only [Nat.mul_add, Nat.mul_one] using one.trans rest, hs⟩

/-- Actual initialization and all source transitions, ending in a configuration which
represents the entire virtual tape contents and every head position. -/
theorem simulate {x y : TM.Config A Q I} {n : ℕ} (run : Trace (TM.advance m) x n y)
    (S : PhysicalTapes I) (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (initial c x S) (clock c n) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  obtain ⟨R,setup,hR⟩ := initializeCache c m x S repr
  obtain ⟨S',body,hS⟩ := from_boundary c m run R hR
  exact ⟨S', setup.trans body, hS⟩

/-- Count distinct physical cells of the same run, through all partial sweeps. -/
theorem simulate_space {x y : TM.Config A Q I} {n cells : ℕ} (run : Trace (TM.advance m) x n y)
    (space : VisitsAtMost m x n cells) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    VisitsAtMost (rule c m) (initial c x S) (clock c n) ((2*(1+5*c.width)+1)*cells) := by
  apply visitsAtMost_of_checkpoints c.width (clock c) space (by simp [clock])
    (by intro k _; simp [clock, Nat.mul_succ, Nat.add_assoc])
  intro k hk
  obtain ⟨z, h, _⟩ := trace_split run hk
  obtain ⟨S', sim, align⟩ := simulate c m h S repr
  exact ⟨z, boundary c z S', h, sim, fun i => (align i).1⟩

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common blank for independently coded tape banks

A distinguished symbol `none` represents the local blank on each bank. Reading
and writing use the tape index in finite control. This coding preserves every
head position and every halting time, and sends loaded or completed tapes to
the literal representation with the same single blank on every tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.CommonBlank

open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq A]

private theorem tape_apply (b : A) (t : Tape A) (o : A × Move) :
    (tape b t).apply (encode b o.1,o.2) = tape b (t.apply o) := by
  unfold Tape.apply tape
  congr 1
  funext i
  simp only [Function.comp_apply]
  split <;> rfl

theorem advance_config (b : I → A) (m : Rule A Q I) (x : Config A Q I) :
    advance (rule b m) (config b x) = (advance m x).map (config b) := by
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, config, tape, rule,h]
  | some z =>
    obtain ⟨q,o⟩ := z
    simp [advance, config, tape, rule,h]
    funext i
    exact tape_apply _ _ _

theorem trace (b : I → A) (m : Rule A Q I) {x y : Config A Q I} {k : ℕ}
    (h : Trace (advance m) x k y) : Trace (advance (rule b m)) (config b x) k (config b y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [advance_config, hs]) ih

theorem reflect (b : I → A) (m : Rule A Q I) {x : Config A Q I} {w : Config (Option A) Q I} {k : ℕ}
    (h : Trace (advance (rule b m)) (config b x) k w) :
    ∃ y, Trace (advance m) x k y ∧ w = config b y := by
  generalize he : config b x = start at h
  induction h generalizing x with
  | nil => exact ⟨_, .nil _,he.symm⟩
  | @cons start u w n hs _ ih =>
    subst start
    rw [advance_config] at hs
    cases step : advance m x with
    | none => simp [step] at hs
    | some y =>
      obtain ⟨z,tr,hw⟩ := ih (show config b y = u by simpa [step] using hs)
      exact ⟨z,.cons step tr,hw⟩

theorem visits_iff (b : I → A) (m : Rule A Q I) (x : Config A Q I) (k s : ℕ) :
    VisitsAtMost (rule b m) (config b x) k s ↔ VisitsAtMost m x k s := by
  constructor
  · rintro ⟨cells,hs,cover⟩
    exact ⟨cells,hs,fun j hj z h i => cover j hj _ (trace b m h) i⟩
  · rintro ⟨cells,hs,cover⟩
    refine ⟨cells,hs,fun j hj w h i => ?_⟩
    obtain ⟨z,hz,hw⟩ := reflect b m h
    subst w
    exact cover j hj z hz i

theorem loaded (b : A) (s : List A) :
    tape b (Tape.loaded b s) = Tape.loaded none (s.map (encode b)) := by
  simp only [tape,Tape.loaded,Tape.mk.injEq,true_and]
  funext i
  cases i with
  | negSucc => simp [encode]
  | ofNat n => cases h : s[n]? <;> simp [h,encode]

theorem whole_tape (b : A) (s : List A) (x : Tape A) (h : whole b s x) :
    whole none (s.map (encode b)) (tape b x) := by
  rw [whole, ← loaded]
  funext i
  exact congrArg (encode b) (congrFun h i)

end Uniform.CommonBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Pipeline.digit_emb _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common alphabet with literal input bits, separator, and blank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM

/-- Input expansion on literal public words. Bits that happen to be zero are expanded
in the same way at every position, including leading positions. -/
theorem expandInput {A : Type} (c : Code A) (varBit : Bool → A) (varSep : A)
    (x y : List Bool) :
    let input := x.map bit ++ sep :: y.map bit
    let data := x.map varBit ++ varSep :: y.map varBit
    let machine := Expand.rule c (parse varBit varSep) emb
    let start : Config Letter (Expand.Phase A c.width) Bool :=
      ⟨.scan, Expand.pair (Tape.loaded none input) (Tape.loaded none [])⟩
    let finish : Config Letter (Expand.Phase A c.width) Bool :=
      ⟨.done, Expand.pair (Tape.loaded none input) (Tape.loaded none ((c.encodeList data).map emb))⟩
    Trace (advance machine) start (2*(c.width+1)*(x.length+1+y.length)+2) finish ∧
      advance machine finish = none := by
  let source := x.map bit ++ sep :: y.map bit
  let virtual := x.map varBit ++ varSep :: y.map varBit
  have matched : source.map (parse varBit varSep) = virtual.map some := by
    simp [source, virtual, List.map_map, Function.comp_def, bit,sep,parse]
  have read (j : ℕ) : parse varBit varSep (Expand.word none source j) = virtual[j]? := by
    have eq := congrArg (fun l : List (Option A) => l[j]?) matched
    simp only [List.getElem?_map] at eq
    rw [Expand.word_nat]
    cases v : source[j]? <;> cases w : virtual[j]? <;> simp_all [parse]
  have run := Expand.run c (parse varBit varSep) emb none virtual source rfl read
  simpa [virtual,source,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

variable {A Q I : Type}

/-- The three-letter serializer executes unchanged over the four-letter public interface.
The alphabet lift makes one transition for each serializer transition and preserves
the complete visited set. -/
theorem execute (c : Code A) (m : Rule A Q I) (q : Q) (blank : A)
    (hb : c.enc blank = fun _ => none) (s : I → List A) (n cells : ℕ)
    (y : Config A Q I) (out : I) (z : List A)
    (run : Trace (advance m) (loadedConfig q blank s) n y) (halt : advance m y = none)
    (result : whole blank z (y.tape out)) (space : VisitsAtMost m (loadedConfig q blank s) n cells) :
    let machine := Uniform.CommonBlank.rule (fun _ : I => (none : Option Bool)) (CommonAlphabet.rule c m)
    let start := loadedConfig (readStart (I := I) c q) (none : Letter)
      (fun i => (c.encodeList (s i)).map emb)
    ∃ finish, Trace (advance machine) start (clock c n) finish ∧ advance machine finish = none ∧
      whole none ((c.encodeList z).map emb) (finish.tape out) ∧
      VisitsAtMost machine start (clock c n) ((2*(1+5*c.width)+1)*cells) := by
  let blanks := fun _ : I => (none : Option Bool)
  let S (i : I) := Tape.loaded none (c.encodeList (s i))
  have rep (i : I) : Represents c (S i) ((loadedConfig q blank s).tape i) :=
    c.represents_loaded blank hb (s i)
  obtain ⟨R,actual,hr⟩ := simulate c m run S rep
  have lifted := Uniform.CommonBlank.trace blanks (CommonAlphabet.rule c m) actual
  have stop := Uniform.CommonBlank.advance_config blanks (CommonAlphabet.rule c m) (boundary c y R)
  rw [simulate_halt c m halt R] at stop
  have cover := (Uniform.CommonBlank.visits_iff blanks (CommonAlphabet.rule c m) _ _ _).2
    (simulate_space c m run space S rep)
  have rend := Uniform.CommonBlank.whole_tape none _ _ (c.whole_of_represents blank hb result (hr out))
  have initial :
      Uniform.CommonBlank.config blanks (initial c (loadedConfig q blank s) S) =
        loadedConfig (readStart (I := I) c q) (none : Letter) (fun i => (c.encodeList (s i)).map emb) := by
    apply congrArg (Config.mk (readStart (I := I) c q))
    funext i
    exact Uniform.CommonBlank.loaded none _
  rw [initial] at lifted cover
  exact ⟨_, lifted, stop, rend, cover⟩

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitVisits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space charge for linear-time scans

Across `t` transitions a tape contributes at most one cell at each of the
`t+1` instants. Summing this bound over the fixed family of tapes applies to
the complete run, including setup, rewinds, and cleanup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Each tape contributes at most one visited cell per instant. -/
theorem visitsAtMost_of_step_count {A Q I : Type} [Fintype I] (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (steps : ℕ) :
    VisitsAtMost m init steps (Fintype.card I * (steps + 1)) := by
  classical
  let endpoint (u : Fin (steps + 1)) : TM.Config A Q I :=
    if h : ∃ c, Trace (TM.advance m) init u.val c then h.choose else init
  let position (p : I × Fin (steps + 1)) := (p.1, ((endpoint p.2).tape p.1).pos)
  refine ⟨Finset.univ.image position, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := position)
  · intro u hu c hc i
    let v : Fin (steps + 1) := ⟨u, by omega⟩
    have h : ∃ d, Trace (TM.advance m) init v.val d := ⟨c, hc⟩
    have he : endpoint v = c := by
      dsimp only [endpoint]
      rw [dite_eq_left h]
      exact trace_endpoint_unique h.choose_spec hc
    exact Finset.mem_image.mpr ⟨(i, v), Finset.mem_univ _, by simp [position, he]⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential fixed-tape machines

When the first rule halts, a single transition preserves all symbols and head
positions and enters the second machine. Both phases use the same tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

variable {A Q R I : Type}

private theorem stay_same (T : TM.Tape A) : T.apply (T.view 0, .stay) = T := by
  cases T with
  | mk p v =>
    simp only [TM.Tape.apply, TM.Move.shift, add_zero, TM.Tape.mk.injEq, true_and]
    funext i
    split_ifs with h
    · rw [h]
    · rfl

variable (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)

private theorem first_step {c d : TM.Config A Q I} (h : TM.advance m c = some d) :
    TM.advance (rule m n entry) (relabel Sum.inl c) = some (relabel Sum.inl d) := by
  unfold TM.advance at *
  cases e : m c.pc (fun i => (c.tape i).view 0) with
  | none => simp [e] at h
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst d
    simp [relabel, rule, e]

theorem first_trace {c d : TM.Config A Q I} {t : ℕ} (h : Trace (TM.advance m) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl c) t (relabel Sum.inl d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (first_step m n entry hs) ih

/-- Account for the transition that passes control between phases. -/
theorem handoff {c : TM.Config A Q I} (h : TM.advance m c = none) :
    TM.advance (rule m n entry) (relabel Sum.inl c) =
      some ⟨Sum.inr entry, c.tape⟩ := by
  have e : m c.pc (fun i => (c.tape i).view 0) = none := by
    simpa [TM.advance] using h
  simp [TM.advance, rule, relabel, e, stay_same]

private theorem second_step (c : TM.Config A R I) :
    TM.advance (rule m n entry) (relabel Sum.inr c) =
      (TM.advance n c).map (relabel Sum.inr) := by
  unfold TM.advance
  cases e : n c.pc (fun i => (c.tape i).view 0) <;> simp [relabel, rule, e]

theorem second_trace {c d : TM.Config A R I} {t : ℕ} (h : Trace (TM.advance n) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inr c) t (relabel Sum.inr d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [second_step, hs]; rfl) ih

/-- A complete run of the two machines, charging exactly one extra step.
The second starts with the absolute contents and head positions left by the first. -/
theorem run {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : Trace (TM.advance m) a s b) (haltFirst : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry, b.tape⟩ t c) (haltSecond : TM.advance n c = none) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) ∧
      TM.advance (rule m n entry) (relabel Sum.inr c) = none := by
  refine ⟨((first_trace m n entry first).trans (.single (handoff m n entry haltFirst))).trans
    (second_trace m n entry second), ?_⟩
  rw [second_step, haltSecond]
  rfl

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoaderRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct cells across table installation and interpretation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

/-- Handoff leaves all head positions fixed. The union of two per-machine
physical cell covers contains every position in the composite run. -/
theorem visitsAtMost {A Q R I : Type} (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)
    {a b : TM.Config A Q I} {z : TM.Config A R I} {s t S T : ℕ}
    (first : Trace (TM.advance m) a s b) (halt : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry,b.tape⟩ t z)
    (firstSpace : VisitsAtMost m a s S) (secondSpace : VisitsAtMost n ⟨entry,b.tape⟩ t T) :
    VisitsAtMost (rule m n entry) (relabel Sum.inl a) (s+1+t) (S+T) := by
  classical
  obtain ⟨set₁,h₁,f₁⟩ := firstSpace
  obtain ⟨set₂,h₂,f₂⟩ := secondSpace
  refine ⟨set₁ ∪ set₂, le_trans (Finset.card_union_le _ _) (Nat.add_le_add h₁ h₂), ?_⟩
  intro u hu c hc i
  by_cases small : u ≤ s
  · obtain ⟨x,hx,_⟩ := trace_split first small
    have eq := trace_endpoint_unique hc (first_trace m n entry hx)
    rw [eq]
    exact Finset.mem_union_left _ (f₁ u small x hx i)
  · have past : s+1 ≤ u := by omega
    let v := u-(s+1)
    have hv : v ≤ t := by dsimp [v]; omega
    obtain ⟨y,hy,_⟩ := trace_split second hv
    have swap := (first_trace m n entry first).trans (Trace.single (handoff m n entry halt))
    have ht := swap.trans (second_trace m n entry hy)
    rw [show s+1+v = u by dsimp [v]; omega] at ht
    rw [trace_endpoint_unique hc ht]
    exact Finset.mem_union_right _ (f₂ v hv y hy i)

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single physical rule for expansion, simulation and compaction

The dedicated public input and output heads are parked throughout simulation.
The two adapters use the designated input and output tapes of the core. Each
change of phase consumes a physical transition. All rules operate on the same
four-letter alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

private theorem putInput {D : Type} (inp : I) (raw dst parked : D) (s : I → D) :
    (inputRoute inp).put (Expand.pair raw dst) (store raw parked s) =
      store raw parked (Function.update s inp dst) := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · by_cases he : i = inp <;> simp [inputRoute,Route.put,Expand.pair,store,Function.update,he]

private theorem putOutput {D : Type} (out : I) (raw dst old : D) (s : I → D) :
    (outputRoute out).put (fun i : Bool => if i then dst else s out) (store raw old s) =
      store raw dst s := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · by_cases he : i = out <;> simp [outputRoute,Route.put,store,he]

variable [Fintype I]

/-- An aligned, halted core with a certified encoded output yields a literal
input-to-output run. Both adapters and their two handoffs are charged. The
linear adapter cell covers add to the core's own space certificate. -/
theorem run (c : Code A) (srcBit : Bool → A) (srcSep srcBlank : A)
    (hb : c.enc srcBlank = fun _ => none) (decode : A → Option Bool)
    (empty : decode srcBlank = none) (digits : ∀ b, decode (srcBit b) = some b)
    (inp out : I) (core : Rule Letter Q I) (q : Q) (x y z : List Bool)
    {t cells : ℕ} (finish : Config Letter Q I)
    (hist : Trace (advance core) ⟨q,coreLoad c srcBit srcSep inp x y⟩ t finish)
    (halt : advance core finish = none)
    (result : finish.tape out = Tape.loaded none ((c.encodeList (z.map srcBit)).map Public.emb))
    (space : VisitsAtMost core ⟨q,coreLoad c srcBit srcSep inp x y⟩ t cells) :
    let m := machine c srcBit srcSep decode inp out core q
    let init := (⟨entry A Q c.width,publicLoad x y⟩ : Config Letter (Control A Q c.width) (Index I))
    let e := expandSteps c.width x y
    let d := compactSteps c.width z
    let K := Fintype.card (Index I)
    let stop := ⟨Sum.inr Compact.Phase.done,
      store (Tape.loaded none (rawWord x y)) (Tape.loaded none (z.map Public.bit)) finish.tape⟩
    Trace (advance m) init (e+1+t+1+d) stop ∧ advance m stop = none ∧
      VisitsAtMost m init (e+1+t+1+d) (2*(e+1)+K+(cells+K)+(2*(d+1)+K)) := by
  let raw := Tape.loaded none (rawWord x y)
  let clean := Tape.loaded none ([] : List Letter)
  let data := Tape.loaded none ((c.encodeList (srcWord srcBit srcSep x y)).map Public.emb)
  let prod := Tape.loaded none (z.map Public.bit)
  let bank := coreLoad c srcBit srcSep inp x y
  let ef := Expand.rule c (Public.parse srcBit srcSep) Public.emb
  let cf := Compact.rule c digit decode Public.bit Option.isNone
  let em := (inputRoute inp).rule ef
  let cm := (outputRoute out).rule cf
  let mid := (coreRoute I).rule core
  let ei := expandSteps c.width x y
  let di := compactSteps c.width z
  let K := Fintype.card (Index I)
  have er := Public.expandInput c srcBit srcSep x y
  have eh : Trace (advance ef) ⟨.scan,Expand.pair raw clean⟩ ei ⟨.done,Expand.pair raw data⟩ := er.1
  have es := visitsAtMost_of_step_count ef (⟨.scan,Expand.pair raw clean⟩) ei
  have eall := (inputRoute inp).lift ef (store raw clean (fun _ => clean)) eh er.2 es
  rw [putInput,putInput,Function.update_eq_self] at eall
  change Trace (advance em) ⟨.scan,publicLoad x y⟩ ei ⟨.done,store raw clean bank⟩ ∧
    advance em ⟨.done,store raw clean bank⟩ = none ∧
    VisitsAtMost em ⟨.scan,publicLoad x y⟩ ei (Fintype.card Bool*(ei+1)+K) at eall
  have mall := (coreRoute I).lift core (store raw clean bank) hist halt space
  rw [core_store,core_store] at mall
  have cr := Compact.run_encoded c digit decode Public.bit Option.isNone none Public.emb digit_emb
    srcBlank srcBit hb empty digits rfl (fun _ => rfl) z
  let input : Bool → Tape Letter := fun i => if i then clean else finish.tape out
  let output : Bool → Tape Letter := fun i => if i then prod else finish.tape out
  have eqIn : (fun i : Bool => if i then clean else finish.tape out) =
      (fun i : Bool => if i then clean else Tape.loaded (Public.emb none)
        ((c.encodeList (z.map srcBit)).map Public.emb)) := by rw [result]; rfl
  have eqOut : (fun i : Bool => if i then prod else finish.tape out) =
      (fun i : Bool => if i then prod else Tape.loaded (Public.emb none)
        ((c.encodeList (z.map srcBit)).map Public.emb)) := by rw [result]; rfl
  have ch : Trace (advance cf) ⟨Compact.start c,input⟩ di ⟨.done,output⟩ := by
    simpa only [input,output,eqIn,eqOut,cf,di,compactSteps,clean,prod] using cr.1
  have cs := visitsAtMost_of_step_count cf (⟨Compact.start c,input⟩) di
  have call := (outputRoute out).lift cf (store raw clean finish.tape) ch (by rfl) cs
  dsimp only [input,output] at call
  rw [putOutput,putOutput] at call
  let partialM := TapeSequence.rule em mid q
  obtain ⟨prefixRun,prefixHalt⟩ := TapeSequence.run em mid q eall.1 eall.2.1 mall.1 mall.2.1
  have preSpace := TapeSequence.visitsAtMost em mid q eall.1 eall.2.1 mall.1 eall.2.2 mall.2.2
  obtain ⟨fullRun,fullHalt⟩ := TapeSequence.run partialM cm (Compact.start c)
    prefixRun prefixHalt call.1 call.2.1
  have allSpace := TapeSequence.visitsAtMost partialM cm (Compact.start c)
    prefixRun prefixHalt call.1 preSpace call.2.2
  exact ⟨fullRun,fullHalt,by simpa [K,ei,di,machine,partialM,em,mid,cm,ef,cf,TapeSequence.relabel,entry] using allSpace⟩

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublicAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Public serialization with a charged and physically aligned output interface -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

theorem executeAligned (c : Code A) (m : Rule A Q I) (q : Q) (blank : A)
    (hb : c.enc blank = fun _ => none) (s : I → List A) (n cells : ℕ)
    (y : Config A Q I) (out : I) (z : List A)
    (run : Trace (advance m) (loadedConfig q blank s) n y) (halt : advance m y = none)
    (result : whole blank z (y.tape out)) (space : VisitsAtMost m (loadedConfig q blank s) n cells) :
    let machine := alignedRule c m out q
    let start := loadedConfig (.boot : Align.Phase (PC A Q I c.width)) (none : Letter)
      (fun j : Option I => match j with | none => [] | some i => (c.encodeList (s i)).map emb)
    ∃ t finish, t ≤ 2*clock c n+3 ∧ Trace (advance machine) start t finish ∧
      advance machine finish = none ∧
      finish.tape (some out) = Tape.loaded none ((c.encodeList z).map emb) ∧
      VisitsAtMost machine start t (2*((2*(1+5*c.width)+1)*cells)) := by
  let old := Uniform.CommonBlank.rule (fun _ : I => (none : Option Bool)) (CommonAlphabet.rule c m)
  let x := loadedConfig (readStart (I := I) c q) (none : Letter) (fun i => (c.encodeList (s i)).map emb)
  obtain ⟨v,actual,stop,data,cover⟩ := execute c m q blank hb s n cells y out z run halt result space
  have zero : (x.tape out).pos=0 := rfl
  have distinct : (none : Letter) ≠ sep := by decide
  have positioned := Align.complete out none sep distinct old zero actual stop
  have budget := Align.visits out none sep distinct old zero actual stop cover
  have eq : Align.initial x none = loadedConfig (.boot : Align.Phase (PC A Q I c.width)) (none : Letter)
      (fun j : Option I => match j with | none => [] | some i => (c.encodeList (s i)).map emb) := by
    apply congrArg (Config.mk (.boot : Align.Phase (PC A Q I c.width)))
    funext j
    cases j <;> rfl
  rw [eq] at positioned budget
  exact ⟨_,_, Align.time out zero actual, positioned, rfl, Align.loaded out none v _ data, budget⟩

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineSource
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a variable-alphabet source with literal binary I/O

The program table depends on the finite source machine and its enumerations.
The two literal input words and the result are run data. One auxiliary head
repositions the designated output before the two-tape compactor reads it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

private theorem input_eq {R : Type} (pc : R) (c : Code A) (srcBit : Bool → A)
    (srcSep : A) (inp : I) (x y : List Bool) :
    loadedConfig pc (none : Letter)
      (fun j : Option I => match j with
        | none => []
        | some i => (c.encodeList (sourceLoad srcBit srcSep inp x y i)).map Public.emb) =
      ⟨pc,coreLoad c srcBit srcSep (some inp) x y⟩ := by
  apply congrArg (Config.mk pc)
  funext i
  cases i with
  | none => simp [coreLoad,load,Function.update]
  | some i =>
    by_cases e : i = inp <;> simp [sourceLoad,coreLoad,load,Function.update,e]

/-- Run the raw four-letter candidate directly. A scheduler may fence, clock or
compose this physical machine before constructing its common transition ROM. -/
theorem literal_from_source [Fintype I] (c : Code A) (srcBit : Bool → A) (srcSep srcBlank : A)
    (hb : c.enc srcBlank = fun _ => none) (decode : A → Option Bool)
    (empty : decode srcBlank = none) (digits : ∀ b, decode (srcBit b) = some b)
    (inp out : I) (m : Rule A Q I) (q : Q) (x y z : List Bool)
    {n cells : ℕ} (finish : Config A Q I)
    (hist : Trace (advance m) (loadedConfig q srcBlank (sourceLoad srcBit srcSep inp x y)) n finish)
    (halt : advance m finish = none) (result : whole srcBlank (z.map srcBit) (finish.tape out))
    (space : VisitsAtMost m (loadedConfig q srcBlank (sourceLoad srcBit srcSep inp x y)) n cells) :
    let candidate := sourceMachine c srcBit srcSep decode inp out m q
    let init := (⟨sourceEntry A Q I c.width,publicLoad x y⟩ : Config Letter _ (Index (Option I)))
    let e := expandSteps c.width x y
    let d := compactSteps c.width z
    let H := Fintype.card (Index (Option I))
    let coreSpace := 2*((2*(1+5*c.width)+1)*cells)
    ∃ ticks stop, ticks ≤ e+1+(2*clock c n+3)+1+d ∧ Trace (advance candidate) init ticks stop ∧
      advance candidate stop = none ∧ stop.tape (.inl true) = Tape.loaded none (z.map Public.bit) ∧
      VisitsAtMost candidate init ticks (2*(e+1)+H+(coreSpace+H)+(2*(d+1)+H)) := by
  obtain ⟨t,w,ht,run,done,word,cells'⟩ := Public.executeAligned c m q srcBlank hb
    (sourceLoad srcBit srcSep inp x y) n cells finish out (z.map srcBit) hist halt result space
  let start : Config Letter (Align.Phase (PC A Q I c.width)) (Option I) :=
    ⟨.boot,coreLoad c srcBit srcSep (some inp) x y⟩
  have hstart := input_eq (Align.Phase.boot : Align.Phase (PC A Q I c.width)) c srcBit srcSep inp x y
  have actual : Trace (advance (Public.alignedRule c m out q)) start t w := by
    dsimp only [start]
    rw [← hstart]
    exact run
  have cover' : VisitsAtMost (Public.alignedRule c m out q) start t
      (2*((2*(1+5*c.width)+1)*cells)) := by
    dsimp only [start]
    rw [← hstart]
    exact cells'
  obtain ⟨trace,stopped,cover⟩ := Pipeline.run c srcBit srcSep srcBlank hb decode empty digits
    (some inp) (some out) (Public.alignedRule c m out q) .boot x y z w actual done word cover'
  exact ⟨_,_,by omega,trace,stopped,rfl,cover⟩

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric syntax and compiler sites for structured P192 programs

A look instruction stores its complete finite branch table. A site stores the
codes for the enclosing ties as well as the code for the current instruction.
The constructor rules below build these data directly from a program family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

variable {X : Type} [Primcodable X]

namespace Effective

variable {letter} {p q : X → Prog A}

theorem key (hp : Effective letter p) : Computable fun x => GeneratorSyntax.key letter (p x) :=
  Computable.fst.comp hp

end Effective

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlphabetDigits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic for numbering finite function tables

The first argument in the domain enumeration supplies the least significant digit.
Decoding takes the domain size as a parameter so that trailing zero digits are retained.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.CNumbering

variable {X : Type*} [Primcodable X]

variable {G H : Type} (g : CNumbering G) (h : CNumbering H)

theorem digit_arrow (f : G → H) (x : G) :
    digit h.size ((g.arrow h).equiv f).val (g.equiv x).val = (h.equiv (f x)).val := by
  rw [digit_arrow_symm, Equiv.symm_apply_apply]

end CommonAlphabet.CNumbering

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorOneHot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform arithmetic for a one-hot alphabet block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.OneHot

open CommonAlphabet

variable {X : Type*} [Primcodable X]

theorem primrec_encode {r b k : X → ℕ} (hr : Primrec r) (hb : Primrec b) (hk : Primrec k) :
    Primrec fun x => encode (r x) (b x) (k x) :=
  Primrec.ite ((Primrec.eq.comp hr hb).not.and (Primrec.eq.comp hk hr))
    (Primrec.const 2) (Primrec.const 0)

theorem computable_encode {r b k : X → ℕ} (hr : Computable r) (hb : Computable b) (hk : Computable k) :
    Computable fun x => encode (r x) (b x) (k x) :=
  (primrec_encode Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp.comp
    (hr.pair (hb.pair hk))

theorem primrec_decode : Primrec₂ decode := by
  have idx := Primrec.list_idxOf.comp (Primrec.const (α := ℕ × List ℕ) 2) Primrec.snd
  exact Primrec.ite (Primrec.nat_lt.comp idx (Primrec.list_length.comp Primrec.snd)) idx Primrec.fst

variable {A : Type} {n : ℕ} (e : A ≃ Fin n) (blank : A)

theorem encode_oneHot (x : A) (i : Fin n) :
    encode (e x).val (e blank).val i.val =
      (CNumbering.ternary.equiv ((oneHot e blank).enc x i)).val := by
  change encode _ _ _ =
    (CNumbering.ternary.equiv (if e x ≠ e blank ∧ i = e x then some true else none)).val
  simp only [encode, ne_eq, Fin.val_inj]
  split <;> rfl

theorem decode_oneHot (bits : Fin n → Option Bool) :
    decode (e blank).val (List.ofFn fun i => (CNumbering.ternary.equiv (bits i)).val) =
      (e ((oneHot e blank).dec bits)).val := by
  let mark := fun i => bits i == some true
  have ord (s : Option Bool) :
      ((CNumbering.ternary.equiv s).val == 2) = (s == some true) := by
    rcases s with _ | (_ | _) <;> rfl
  have idx : (List.ofFn fun i => (CNumbering.ternary.equiv (bits i)).val).idxOf 2 =
      (List.finRange n).findIdx mark := by
    rw [List.ofFn_eq_map, List.idxOf, List.findIdx_map]
    congr 1
    exact funext fun i => ord (bits i)
  unfold decode
  rw [idx, List.length_ofFn]
  change _ = (e ((((List.finRange n).find? mark).map e.symm).getD blank)).val
  rw [List.find?_eq_getElem?_findIdx]
  by_cases h : (List.finRange n).findIdx mark < n <;> simp [h]

theorem decode_oneHot_all (bits : Fin n → Option Bool) :
    decode (e blank).val ((CNumbering.fin n).all.map fun i => (CNumbering.ternary.equiv (bits i)).val) =
      (e ((oneHot e blank).dec bits)).val := by
  rw [← decode_oneHot e blank bits, CNumbering.all, List.map_map, List.ofFn_eq_map]
  rfl

end Generator.OneHot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable ranks for every state of the fixed-width alphabet simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.CNumbering (phases)

namespace Generator
open CommonAlphabet IntegerMultiplication

namespace Phase

variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
variable (w : ℕ → ℕ) (ha : Computable fun x => (a x).size)
  (hq : Computable fun x => (q x).size) (hw : Computable w)

theorem states_view (x : ℕ) (v : PC (A x) (Q x) I (w x)) :
    (states a q i w (ha := ha) (hq := hq) (hw := hw)).view x v = view a q i w x v := by
  cases v with
  | ready => rfl
  | work => rfl
  | rewind => rfl
  | readBlock =>
    change read _ (i.all.map (fun l => ((List.finRange _).map id).map _)) _ = _
    simp [view,read,Presentation.scalar,CNumbering.fin]
    rfl

end Phase
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseLists
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable operations on the read buffer of the alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet

variable {X R S T : Type} [Primcodable X] [Primcodable R] [Primcodable S] [Primcodable T]

/-- Apply a computable binary operation along matching positions of two lists. -/
theorem computable_zipWith [Inhabited R] [Inhabited S]
    {xs : X → List R} {ys : X → List S} {f : X → R × S → T}
    (ha : Computable xs) (hb : Computable ys) (hf : Computable₂ f) :
    Computable fun x => List.zipWith (fun a b => f x (a,b)) (xs x) (ys x) := by
  have n := Primrec.nat_min.to_comp.comp (Computable.list_length.comp ha) (Computable.list_length.comp hb)
  have getLeft := (Primrec.list_getD (default : R)).to_comp.comp
    (ha.comp (Computable.fst (α := X) (β := ℕ))) Computable.snd
  have getRight := (Primrec.list_getD (default : S)).to_comp.comp
    (hb.comp (Computable.fst (α := X) (β := ℕ))) Computable.snd
  apply (computable_rangeMap n (hf.comp Computable.fst (getLeft.pair getRight)).to₂).of_eq
  intro x
  apply List.ext_getElem
  · simp
  · intro i hi hj
    obtain ⟨hi₁, hi₂⟩ : i < (xs x).length ∧ i < (ys x).length := by simpa using hj
    simp [hi₁, hi₂]

theorem computable_replicate {n : X → ℕ} {v : X → R} (hn : Computable n) (hv : Computable v) :
    Computable fun x => List.replicate (n x) (v x) := by
  simpa only [List.map_const', List.length_range] using
    computable_rangeMap hn (f := fun x _ => v x) (hv.comp Computable.fst).to₂

namespace PhaseLists

theorem zipWith_map {A B C D : Type} (domain : List A) (f : B → C → D) (g : A → B) (h : A → C) :
    List.zipWith f (domain.map g) (domain.map h) = domain.map fun x => f (g x) (h x) := by
  rw [List.zipWith_map, List.zipWith_self]

theorem fin_all {n : ℕ} : (CNumbering.fin n).all = List.finRange n := by
  change (List.finRange n).map id = _
  exact List.map_id _

theorem set_finRange_map {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (v : A) :
    ((List.finRange n).map f).set i.val v = (List.finRange n).map (Function.update f i v) := by
  simp [(List.nodup_finRange n).map_update]

theorem computable_stash {k : X → ℕ} {b : X → List (List ℕ)} {r : X → List ℕ}
    (hk : Computable k) (hb : Computable b) (hr : Computable r) :
    Computable fun x => stash (k x) (b x) (r x) :=
  computable_zipWith hb hr
    (Primrec.list_set.to_comp.comp (Computable.fst.comp Computable.snd)
      ((hk.comp Computable.fst).pair (Computable.snd.comp Computable.snd))).to₂

theorem stash_view {I : Type} {w : ℕ} (indices : CNumbering I) (buf : I → Letters w)
    (j : Fin w) (read : I → Option Bool) :
    stash j.val (bufferView indices buf) (indices.all.map fun i => (CNumbering.ternary.equiv (read i)).val) =
      bufferView indices (CommonAlphabet.stash buf j read) := by
  simp only [stash, bufferView, zipWith_map, fin_all, set_finRange_map]
  apply List.map_congr_left
  intro i _
  congr 1
  exact (Function.comp_update (fun v => (CNumbering.ternary.equiv v).val) (buf i) j (read i)).symm

end PhaseLists
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable read-block transition of the fixed-width controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase

open CommonAlphabet IntegerMultiplication

theorem computable_execRead {X : Type} [Primcodable X] {w blank : X → ℕ}
    {r : X → List ℕ} {v : X → ℕ × List (List ℕ) × ℕ}
    (hw : Computable w) (hb : Computable blank) (hr : Computable r) (hv : Computable v) :
    Computable fun x => execRead (w x) (blank x) (r x) (v x) := by
  have hq := Computable.fst.comp hv
  have hj := Computable.snd.comp (Computable.snd.comp hv)
  have buf := PhaseLists.computable_stash hj (Computable.fst.comp (Computable.snd.comp hv)) hr
  have adv := Computable.succ.comp hj
  have inside : Computable (fun x => read (v x).1 (PhaseLists.stash (v x).2.2 (v x).2.1 (r x))
      ((v x).2.2+1)) :=
    Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInl.comp (hq.pair (buf.pair adv))))
  have parsed := computable_map (fallback := fun _ => []) buf
    (OneHot.primrec_decode.to_comp.comp (hb.comp Computable.fst) Computable.snd).to₂ (Computable.const [])
  have donePhase : Computable (fun x => rewind (v x).1
      ((PhaseLists.stash (v x).2.2 (v x).2.1 (r x)).map (OneHot.decode (blank x))) 0) :=
    Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInr.comp (hq.pair (parsed.pair (Computable.const 0)))))
  exact (Computable.cond (Primrec.nat_lt.decide.to_comp.comp adv hw) inside donePhase).pair
    (computable_map (fallback := fun _ => 0) hr (Computable.snd.pair (Computable.const 2)).to₂ (Computable.const 0))

variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)

theorem observe_read (blank : ∀ x, A x) (m : ∀ x, TM.Rule (A x) (Q x) I) (x : ℕ)
    (z : Q x) (buf : I → Letters (a x).size) (j : Fin (a x).size) (r : I → Option Bool) :
    observe a q i (fun t => (a t).size) x
      (CommonAlphabet.rule (oneHot (a x).equiv (blank x)) (m x) (.readBlock z buf j) r) =
      some (execRead (a x).size ((a x).equiv (blank x)).val (ranks i r)
        (((q x).equiv z).val, i.all.map (fun l => (List.finRange (a x).size).map
          fun k => (CNumbering.ternary.equiv (buf l k)).val), j.val)) := by
  let e := (a x).equiv
  let c := oneHot e (blank x)
  have width : c.width = (a x).size := rfl
  have st := PhaseLists.stash_view i buf j r
  simp only [PhaseLists.bufferView, PhaseLists.fin_all] at st
  have dec (b : Letters (a x).size) :
      OneHot.decode (e (blank x)).val ((List.finRange (a x).size).map fun k => (CNumbering.ternary.equiv (b k)).val) =
        (e (c.dec b)).val := by
    simpa only [List.ofFn_eq_map] using OneHot.decode_oneHot e (blank x) b
  change observe a q i (fun t => (a t).size) x (CommonAlphabet.rule c (m x) (.readBlock z buf j) r) = _
  unfold execRead
  simp only [observe, CommonAlphabet.rule]
  change some (view a q i (fun t => (a t).size) x (atIndex c.width _ _ (j.val+1)), _) = _
  by_cases h : j.val+1 < (a x).size
  · simp [atIndex, width, h, view, ranks, st]
    constructor <;> intros <;> rfl
  · simp [atIndex, width, h, view, ranks, st, List.map_map, Function.comp_def, dec, c, e, first]
    constructor <;> intros <;> rfl

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseReady
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The simulated source transition in the generated alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open CommonAlphabet IntegerMultiplication
variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
  (ha : Computable fun x => (a x).size)
  (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ))

theorem computable_execReady {X : Type} [Primcodable X]
    (hrws : Computable₂ rows) {j : X → ℕ} {r : X → List ℕ} {v : X → ℕ × List ℕ}
    (hj : Computable j) (hr : Computable r) (hv : Computable v) :
    Computable fun x => execReady a i ha rows (j x) (r x) (v x) := by
  let call := fun x => rows (j x) ((v x).1,CNumbering.encodeBase (a (j x)).size (v x).2)
  have get : Computable call := hrws.comp hj ((Computable.fst.comp hv).pair
    (CNumbering.primrec_encodeBase.to_comp.comp (ha.comp hj) (Computable.snd.comp hv)))
  apply Computable.option_map get
  have next : Computable (fun z : X × (ℕ × ℕ) => z.2.1) := Computable.fst.comp (Computable.snd (α := X) (β := ℕ × ℕ))
  have op : Computable (fun z : X × (ℕ × ℕ) => (actions a i ha).decode (j z.1) z.2.2) := (actions a i ha).decode_eff.comp (hj.comp Computable.fst) (Computable.snd.comp Computable.snd)
  have state : Computable (fun z : X × (ℕ × ℕ) => work z.2.1 ((actions a i ha).decode (j z.1) z.2.2) 0 0) := Computable.sumInr.comp (Computable.sumInl.comp
    (next.pair (op.pair (Computable.const ((0,0) : ℕ × ℕ)))))
  have holdR : Computable fun x : X => (r x).map (fun s => ((s,1) : ℕ × ℕ)) :=
    computable_map (fallback := fun _ => 0) hr (Computable.snd.pair (Computable.const 1)).to₂
      (Computable.const 0)
  exact (state.pair (holdR.comp Computable.fst)).to₂

theorem observe_ready (blank : ∀ x, A x) (machine : ∀ x, TM.Rule (A x) (Q x) I)
    (h : ∀ x z r, rows x (((q x).equiv z).val, (i.arrow (a x) |>.equiv r).val) =
      (machine x z r).map (fun v => (((q x).equiv v.1).val,
        (i.arrow ((a x).prod CNumbering.move) |>.equiv v.2).val)))
    (x : ℕ) (z : Q x) (c : I → A x) (r : I → Option Bool) :
    observe a q i (fun j => (a j).size) x
      (CommonAlphabet.rule (oneHot (a x).equiv (blank x)) (machine x) (.ready z c) r) =
    execReady a i ha rows x (ranks i r)
      (((q x).equiv z).val,i.all.map fun l => ((a x).equiv (c l)).val) := by
  unfold execReady
  rw [CNumbering.encodeBase_arrow,h]
  change ((machine x z c).map _).map _ = _
  cases he : machine x z c with
  | none => rfl
  | some u =>
    obtain ⟨y,op⟩ := u
    simp only [Option.map_some,Presentation.decode_rank]
    apply congrArg some
    apply Prod.ext
    · rfl
    · simp only [moves,ranks,List.map_map,CommonAlphabet.hold]
      rfl

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseWork
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical write, align, and rewind transitions of the one-hot simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open CommonAlphabet IntegerMultiplication

variable {X R : Type} [Primcodable X] [Primcodable R]

private theorem ifEq {n : X → ℕ} (hn : Computable n) (k : ℕ) {a b : X → R}
    (ha : Computable a) (hb : Computable b) :
    Computable fun x => if n x = k then a x else b x :=
  (Computable.cond (Primrec.eq.decide.to_comp.comp hn (Computable.const k)) ha hb).of_eq
    fun _ => by simp

private theorem ifLt {j w : X → ℕ} (hj : Computable j) (hw : Computable w) {a b : X → R}
    (ha : Computable a) (hb : Computable b) :
    Computable fun x => if j x < w x then a x else b x :=
  (Computable.cond (Primrec.nat_lt.decide.to_comp.comp hj hw) ha hb).of_eq fun _ => by simp

private theorem work_eff {q m j : X → ℕ} {o : X → Actions} (hq : Computable q)
    (ho : Computable o) (hm : Computable m) (hj : Computable j) :
    Computable fun x => work (q x) (o x) (m x) (j x) :=
  Computable.sumInr.comp (Computable.sumInl.comp (hq.pair (ho.pair (hm.pair hj))))

private theorem alignMove_eff : Primrec₂ alignMove :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1))

theorem computable_execWork {w ni blank : X → ℕ} {r : X → List ℕ} {v : X → ℕ × Actions × ℕ × ℕ}
    (hw : Computable w) (hi : Computable ni) (hb : Computable blank) (hr : Computable r) (hv : Computable v) :
    Computable fun x => execWork (w x) (ni x) (blank x) (r x) (v x) := by
  have hq := Computable.fst.comp hv
  have ho := Computable.fst.comp (Computable.snd.comp hv)
  have hm := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hv))
  have hj := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hv))
  have hn := Primrec.nat_add.to_comp.comp hj (Computable.const 1)
  apply Computable.pair
  · apply ifLt hn hw (work_eff hq ho hm hn)
    apply ifEq hm 0 (work_eff hq ho (Computable.const 1) (Computable.const 0))
    apply ifEq hm 1 (work_eff hq ho (Computable.const 2) (Computable.const 0))
    exact Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInl.comp
      (hq.pair ((computable_replicate hi (computable_replicate hw (Computable.const 0))).pair (Computable.const 0)))))
  · apply ifEq hm 0
    · apply computable_map ho _ (Computable.const (0,0))
      exact ((OneHot.computable_encode (Computable.fst.comp Computable.snd)
        (hb.comp Computable.fst) (hj.comp Computable.fst)).pair (Computable.const 2)).to₂
    · apply computable_zipWith (f := fun x p => (p.2, alignMove (v x).2.2.1 p.1.2)) ho hr
      exact ((Computable.snd.comp Computable.snd).pair (alignMove_eff.to_comp.comp
        (hm.comp Computable.fst) (Computable.snd.comp (Computable.fst.comp Computable.snd)))).to₂

theorem computable_execRewind {w : X → ℕ} {r : X → List ℕ} {v : X → ℕ × List ℕ × ℕ}
    (hw : Computable w) (hr : Computable r) (hv : Computable v) :
    Computable fun x => execRewind (w x) (r x) (v x) := by
  have hq := Computable.fst.comp hv
  have ha := Computable.fst.comp (Computable.snd.comp hv)
  have hj := Computable.snd.comp (Computable.snd.comp hv)
  have hn := Primrec.nat_add.to_comp.comp hj (Computable.const 1)
  apply Computable.pair
  · apply ifLt hn hw
    · exact Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInr.comp (hq.pair (ha.pair hn))))
    · exact Computable.sumInl.comp (hq.pair ha)
  · exact computable_map hr (Computable.snd.pair (Computable.const 0)).to₂ (Computable.const 0)

private theorem alignMove₁ (d : TM.Move) :
    alignMove 1 (CNumbering.move.equiv d).val = (CNumbering.move.equiv (turn₁ d)).val := by
  cases d <;> rfl

private theorem alignMove₂ (d : TM.Move) :
    alignMove 2 (CNumbering.move.equiv d).val = (CNumbering.move.equiv (turn₂ d)).val := by
  cases d <;> rfl

variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
variable (x : ℕ) (blank : A x) (m : TM.Rule (A x) (Q x) I)

theorem observe_work (z : Q x) (op : I → A x × TM.Move) (mode : Mode)
    (j : Fin (a x).size) (r : I → Option Bool) :
    observe a q i (fun n => (a n).size) x
      (CommonAlphabet.rule (oneHot (a x).equiv blank) m (.work z op mode j) r) =
      some (execWork (a x).size i.size ((a x).equiv blank).val (ranks i r)
        (((q x).equiv z).val, i.all.map (fun t =>
          (((a x).equiv (op t).1).val,(CNumbering.move.equiv (op t).2).val)),
          (CNumbering.mode.equiv mode).val, j.val)) := by
  have hm₀ : (CNumbering.mode.equiv .write).val = 0 := rfl
  have hm₁ : (CNumbering.mode.equiv .align₁).val = 1 := rfl
  have hm₂ : (CNumbering.mode.equiv .align₂).val = 2 := rfl
  have hw : (oneHot (a x).equiv blank).width = (a x).size := rfl
  cases mode <;> by_cases h : j.val + 1 < (a x).size <;>
    simp [CommonAlphabet.rule, atIndex, hw, h, observe, view, execWork, moves, ranks, hm₀, hm₁, hm₂,
      List.map_map, Function.comp_def,
      OneHot.encode_oneHot, alignMove₁, alignMove₂, readStart, CNumbering.all] <;> try rfl
  simp [Option.map, emptyBuffer, List.map_const', first, hold,
    show (CNumbering.ternary.equiv none).val = 0 from rfl]

theorem observe_rewind (z : Q x) (c : I → A x) (j : Fin (a x).size) (r : I → Option Bool) :
    observe a q i (fun n => (a n).size) x
      (CommonAlphabet.rule (oneHot (a x).equiv blank) m (.rewind z c j) r) =
      some (execRewind (a x).size (ranks i r)
        (((q x).equiv z).val, i.all.map (fun t => ((a x).equiv (c t)).val), j.val)) := by
  have hw : (oneHot (a x).equiv blank).width = (a x).size := rfl
  by_cases h : j.val + 1 < (a x).size <;>
    simp [CommonAlphabet.rule, atIndex, hw, h, observe, view, execRewind, moves, ranks, List.map_map, Function.comp_def] <;> rfl

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlphabetRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a varying finite source alphabet to one computable ROM family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase
open CommonAlphabet IntegerMultiplication
variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
  (ha : Computable fun x => (a x).size) (hq : Computable fun x => (q x).size)
  (blank : ∀ x, A x) (hb : Computable fun x => ((a x).equiv (blank x)).val)
  (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (hrws : Computable₂ rows)

variable {X : Type} [Primcodable X]

private theorem computable_scan {w b : X → ℕ} {r : X → List ℕ}
    {v : X → (ℕ × List (List ℕ) × ℕ) ⊕ (ℕ × List ℕ × ℕ)}
    (hw : Computable w) (hb : Computable b) (hr : Computable r) (hv : Computable v) :
    Computable fun x => scan (w x) (b x) (r x) (v x) :=
  Computable.sumCasesOn hv
    (Computable.option_some.comp (computable_execRead (hw.comp Computable.fst)
      (hb.comp Computable.fst) (hr.comp Computable.fst) Computable.snd)).to₂
    (Computable.option_some.comp (computable_execRewind (hw.comp Computable.fst)
      (hr.comp Computable.fst) Computable.snd)).to₂

private theorem computable_active {w b : X → ℕ} {r : X → List ℕ} (ni : ℕ)
    {v : X → (ℕ × Actions × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × ℕ) ⊕ (ℕ × List ℕ × ℕ)}
    (hw : Computable w) (hb : Computable b) (hr : Computable r) (hv : Computable v) :
    Computable fun x => active (w x) ni (b x) (r x) (v x) :=
  Computable.sumCasesOn hv
    (Computable.option_some.comp (computable_execWork (hw.comp Computable.fst)
      (Computable.const ni) (hb.comp Computable.fst) (hr.comp Computable.fst) Computable.snd)).to₂
    (computable_scan (hw.comp Computable.fst) (hb.comp Computable.fst)
      (hr.comp Computable.fst) Computable.snd).to₂

include hb hrws in
theorem computable_next {x : X → ℕ} {r : X → List ℕ} {v : X → State}
    (hx : Computable x) (hr : Computable r) (hv : Computable v) :
    Computable fun k => next a i ha blank rows (x k) (r k) (v k) :=
  Computable.sumCasesOn hv
    (computable_execReady a i ha rows hrws (hx.comp Computable.fst)
      (hr.comp Computable.fst) Computable.snd).to₂
    (computable_active i.size ((ha.comp hx).comp Computable.fst) ((hb.comp hx).comp Computable.fst)
      (hr.comp Computable.fst) Computable.snd).to₂

set_option quotPrecheck false
local notation "p" => states a q i (fun x => (a x).size) (ha := ha) (hq := hq) (hw := ha)
local notation "dataReads" => cached (fun _ => CNumbering.ternary) i (Computable.const 3)

include hb hrws in
theorem computable_packed : Computable₂ (packed a q i ha hq blank rows) := by
  apply Computable.option_map (computable_next a i ha blank hb rows hrws Computable.fst
    ((dataReads).decode_eff.comp Computable.fst (Computable.snd.comp Computable.snd))
    ((p).decode_eff.comp Computable.fst (Computable.fst.comp Computable.snd)))
  exact (((p).encode_eff.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
    ((ternaryActions i).encode_eff.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd))).to₂

variable (machine : ∀ x, TM.Rule (A x) (Q x) I)
  (hcorrect : ∀ x z r, rows x (((q x).equiv z).val, (i.arrow (a x) |>.equiv r).val) =
    (machine x z r).map (fun v => (((q x).equiv v.1).val,
      (i.arrow ((a x).prod CNumbering.move) |>.equiv v.2).val)))

local notation "code" => fun x => oneHot (a x).equiv (blank x)
local notation "num" => fun x => CNumbering.controller (a x) (q x) i (a x).size

include hcorrect in
theorem observe_next (x : ℕ) (s : PC (A x) (Q x) I (a x).size) (r : I → Option Bool) :
    observe a q i (fun j => (a j).size) x ((CommonAlphabet.rule (code x) (machine x)) s r) =
      next a i ha blank rows x (ranks i r) (view a q i (fun j => (a j).size) x s) := by
  cases s with
  | ready z c => exact observe_ready a q i ha rows blank machine hcorrect x z c r
  | work z op mode j => exact observe_work a q i x (blank x) (machine x) z op mode j r
  | readBlock z buf j => exact observe_read a q i blank machine x z buf j r
  | rewind z c j => exact observe_rewind a q i x (blank x) (machine x) z c j r

include hcorrect in
theorem packed_correct (x : ℕ) (s : PC (A x) (Q x) I (a x).size) (r : I → Option Bool) :
    packed a q i ha hq blank rows x (((num x).equiv s).val,(i.arrow CNumbering.ternary |>.equiv r).val) =
      ((CommonAlphabet.rule (code x) (machine x)) s r).map
        (fun z => (((num x).equiv z.1).val,(i.arrow (CNumbering.ternary.prod CNumbering.move) |>.equiv z.2).val)) := by
  unfold packed
  rw [(p).decode_rank,(dataReads).decode_rank,states_view]
  change (next a i ha blank rows x (ranks i r) (view _ _ _ _ _ _)).map _ = _
  rw [← observe_next a q i ha blank rows machine hcorrect]
  cases he : CommonAlphabet.rule (code x) (machine x) s r with
  | none => rfl
  | some u =>
    rcases u with ⟨y,o⟩
    change some ((p).encode x (view a q i (fun t => (a t).size) x y),(ternaryActions i).encode x (moves i o)) = _
    rw [← states_view a q i (fun t => (a t).size) (ha := ha) (hq := hq) (hw := ha) x y]
    exact congrArg some (Prod.ext ((p).encode_view x y) ((ternaryActions i).encode_view x o))

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric transitions of the two-phase stack compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.StackRows
open CommonAlphabet.CNumbering

theorem primrec_first : Primrec₂ first := by
  have hm : Primrec fun v : ℕ × ℕ => 3*v.2 := Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.nat_add.comp (Primrec.const 1) hm)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 1) (Primrec.const 2)) hm)

theorem primrec_second : Primrec₂ second :=
  Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 3)
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd))

variable {X : Type} [Primcodable X]

theorem primrec_cmds {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f)
    {a i acts tops : X → ℕ} (ha : Primrec a) (hi : Primrec i) (hc : Primrec acts) (ht : Primrec tops) :
    Primrec fun x => cmds f (a x) (i x) (acts x) (tops x) :=
  primrec_encodeBase.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp ha (Primrec.const 1)) (Primrec.const 3))
    (Primrec.list_map (Primrec.list_range.comp hi)
      (hf.comp
        (primrec_digit (Primrec.nat_add.comp (ha.comp Primrec.fst) (Primrec.const 2))
          (hc.comp Primrec.fst) Primrec.snd)
        (primrec_digit (Primrec.nat_add.comp (ha.comp Primrec.fst) (Primrec.const 1))
          (ht.comp Primrec.fst) Primrec.snd)).to₂)

theorem computable_cmds {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f)
    {a i acts tops : X → ℕ} (ha : Computable a) (hi : Computable i)
    (hc : Computable acts) (ht : Computable tops) :
    Computable fun x => cmds f (a x) (i x) (acts x) (tops x) :=
  (primrec_cmds hf Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp.comp (ha.pair (hi.pair (hc.pair ht)))

/-- Uniform computability of the tape compiler for varying state, tape, and letter counts. -/
theorem computable_row {a q i : ℕ → ℕ} {orig : ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (ha : Computable a) (hq : Computable q) (hi : Computable i) (hm : Computable₂ orig) :
    Computable₂ (fun j p => row (a j) (q j) (i j) (orig j) p) := by
  let b j := (a j+2)^i j
  have hb : Computable b := (KernelComputableAddress.primrec_pow
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) Primrec.snd).to_comp.comp (ha.pair hi)
  let X := ℕ × (ℕ × ℕ)
  have state : Computable fun p : X => p.2.1 := Computable.fst.comp Computable.snd
  have top : Computable fun p : X => p.2.2 := Computable.snd.comp Computable.snd
  let z (p : X) := p.2.1 - q p.1
  have hz : Computable z := Primrec.nat_sub.to_comp.comp state (hq.comp Computable.fst)
  have h₀ : Computable fun p : X => (orig p.1 p.2).map fun r =>
      (q p.1+(r.2+b p.1*r.1),cmds first (a p.1) (i p.1) r.2 p.2.2) := by
    apply Computable.option_map hm
    let idx : X × (ℕ × ℕ) → ℕ := fun v => v.1.1
    have j : Computable idx := Computable.fst.comp Computable.fst
    have l : Computable fun v : X × (ℕ × ℕ) => v.2.1 := Computable.fst.comp Computable.snd
    have r : Computable fun v : X × (ℕ × ℕ) => v.2.2 := Computable.snd.comp Computable.snd
    exact (Primrec.nat_add.to_comp.comp (hq.comp j) (Primrec.nat_add.to_comp.comp r
      (Primrec.nat_mul.to_comp.comp (hb.comp j) l))).pair
      (computable_cmds primrec_first (ha.comp j) (hi.comp j) r (top.comp Computable.fst))
  have h₁ : Computable fun p : X => some (z p / b p.1,
      cmds second (a p.1) (i p.1) (z p % b p.1) p.2.2) :=
    Computable.option_some.comp ((Primrec.nat_div.to_comp.comp hz (hb.comp Computable.fst)).pair
      (computable_cmds primrec_second (ha.comp Computable.fst) (hi.comp Computable.fst)
        (Primrec.nat_mod.to_comp.comp hz (hb.comp Computable.fst)) top))
  exact (Computable.cond (Primrec.nat_lt.decide.to_comp.comp state (hq.comp Computable.fst))
    h₀ h₁).of_eq fun p => by simp [row,b,z]

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transitions for the public output compactor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

open CommonAlphabet.CNumbering

variable {X : Type} [Primcodable X]

private theorem scanCount_eff {w : X → ℕ} (hw : Primrec w) : Primrec fun x => scanCount (w x) :=
  Primrec.nat_mul.comp (KernelComputableAddress.primrec_pow (Primrec.const 3) hw) hw

private theorem scanState_eff {w b j : X → ℕ} (hw : Primrec w) (hb : Primrec b)
    (hj : Primrec j) : Primrec fun x => scanState (w x) (b x) (j x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp hj (Primrec.nat_mul.comp hw hb)) (Primrec.const 2)

private theorem emitState_eff {w d : X → ℕ} (hw : Primrec w) (hd : Primrec d) :
    Primrec fun x => emitState (w x) (d x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (scanCount_eff hw) hd) (Primrec.const 2)

private theorem backState_eff {w j : X → ℕ} (hw : Primrec w) (hj : Primrec j) :
    Primrec fun x => backState (w x) (j x) :=
  emitState_eff hw (Primrec.nat_add.comp (Primrec.const 3) hj)

theorem primrec_storeDigit {w b j v : X → ℕ} (hw : Primrec w) (hb : Primrec b)
    (hj : Primrec j) (hv : Primrec v) : Primrec fun x => storeDigit (w x) (b x) (j x) (v x) :=
  primrec_encodeBase.comp (Primrec.const 3) (Primrec.list_map (Primrec.list_range.comp hw)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (hj.comp Primrec.fst)) (hv.comp Primrec.fst)
      (primrec_digit (Primrec.const 3) (hb.comp Primrec.fst) Primrec.snd)).to₂)

private theorem operations_eff {s d i j : X → ℕ} (hs : Primrec s) (hd : Primrec d)
    (hi : Primrec i) (hj : Primrec j) : Primrec fun x => operations (s x) (d x) (i x) (j x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp hi (Primrec.nat_mul.comp (Primrec.const 3) hs))
    (Primrec.nat_mul.comp (Primrec.const 12) (Primrec.nat_add.comp hj (Primrec.nat_mul.comp (Primrec.const 3) hd)))

/-- Every branch of a numeric compactor row is primitive recursive when the block
classification is supplied as an argument. Only its value on the newly scanned buffer is used. -/
private theorem row_eff {w s top d : X → ℕ} (hw : Primrec w) (hs : Primrec s)
    (ht : Primrec top) (hd : Primrec d) :
    Primrec fun x => row (w x) (fun _ => d x) (s x,top x) := by
  let src x := digit 4 (top x) 0
  let dst x := digit 4 (top x) 1
  let body x := s x-2
  let tail x := body x-scanCount (w x)
  let idx x := body x % w x
  let buf x := storeDigit (w x) (body x/w x) (idx x) (src x-1)
  let go (next sm dm : X → ℕ) x := some (next x,operations (src x) (dst x) (sm x) (dm x))
  have srcE : Primrec src := primrec_digit (Primrec.const 4) ht (Primrec.const 0)
  have dstE : Primrec dst := primrec_digit (Primrec.const 4) ht (Primrec.const 1)
  have goE {next sm dm : X → ℕ} (h : Primrec next) (i : Primrec sm) (j : Primrec dm) :
      Primrec (go next sm dm) := Primrec.option_some.comp (h.pair (operations_eff srcE dstE i j))
  have bodyE : Primrec body := Primrec.nat_sub.comp hs (Primrec.const 2)
  have tailE : Primrec tail := Primrec.nat_sub.comp bodyE (scanCount_eff hw)
  have idxE : Primrec idx := Primrec.nat_mod.comp bodyE hw
  have bufE : Primrec buf := primrec_storeDigit hw (Primrec.nat_div.comp bodyE hw) idxE
    (Primrec.nat_sub.comp srcE (Primrec.const 1))
  have prev := Primrec.ite (Primrec.eq.comp dstE (Primrec.const 0))
    (goE (Primrec.const 1) (Primrec.const 1) (Primrec.const 2))
    (goE (backState_eff hw (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0))
  have scan := goE (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp idxE) hw)
    (scanState_eff hw bufE (Primrec.succ.comp idxE)) (emitState_eff hw hd))
    (Primrec.const 2) (Primrec.const 1)
  have emit := Primrec.ite (Primrec.eq.comp tailE (Primrec.const 0))
    (goE (backState_eff hw (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0))
    (Primrec.option_some.comp ((scanState_eff hw (Primrec.const 0) (Primrec.const 0)).pair
      (operations_eff srcE (Primrec.succ.comp tailE) (Primrec.const 1) (Primrec.const 2))))
  have next := Primrec.succ.comp (Primrec.nat_sub.comp tailE (Primrec.const 3))
  have back := goE (Primrec.ite (Primrec.nat_lt.comp next hw) (backState_eff hw next) (Primrec.const 0))
    (Primrec.const 0) (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) prev (Primrec.ite
    (Primrec.eq.comp hs (Primrec.const 1)) (Primrec.const none) (Primrec.ite
      (Primrec.nat_lt.comp bodyE (scanCount_eff hw)) scan (Primrec.ite
        (Primrec.nat_lt.comp tailE (Primrec.const 3)) emit back)))

theorem computable_row {w : ℕ → ℕ} {decode : ℕ → ℕ → ℕ}
    (hw : Computable w) (hd : Computable₂ decode) :
    Computable₂ (fun j p => row (w j) (decode j) p) := by
  let buf (v : ℕ × (ℕ × ℕ)) :=
    storeDigit v.1 ((v.2.1-2)/v.1) ((v.2.1-2)%v.1) (digit 4 v.2.2 0-1)
  have s : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.1-2 :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)
  have hb : Primrec buf := primrec_storeDigit Primrec.fst (Primrec.nat_div.comp s Primrec.fst)
    (Primrec.nat_mod.comp s Primrec.fst) (Primrec.nat_sub.comp
      (primrec_digit (Primrec.const 4) (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 1))
  have args := (hw.comp Computable.fst).pair (Computable.snd (α := ℕ) (β := ℕ × ℕ))
  have cls := hd.comp Computable.fst (hb.to_comp.comp args)
  have raw := (row_eff (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp.comp (args.pair cls)
  apply raw.of_eq
  intro p
  dsimp [row,buf]

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStackRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition rows of the physical stack-machine compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.StackRows

open IntegerMultiplication CommonAlphabet
variable {A Q I : Type}

private theorem commandRank (a : CNumbering A) (v : Option A) (m : TM.Move) :
    ((a.option.prod CNumbering.move).equiv (v,m)).val =
      (CNumbering.move.equiv m).val + 3*(a.option.equiv v).val := rfl

theorem first_eq (a : CNumbering A) (op : SM.Action A) (top : Option A) :
    first ((action a).equiv op).val (a.option.equiv top).val =
      ((a.option.prod CNumbering.move).equiv (op.first top)).val := by
  cases op <;> cases top <;> simp only [SM.Action.first,commandRank] <;> simp [first,CNumbering.move]
  all_goals rfl

theorem second_eq (a : CNumbering A) (op : SM.Action A) (top : Option A) :
    second ((action a).equiv op).val (a.option.equiv top).val =
      ((a.option.prod CNumbering.move).equiv (op.second top)).val := by
  cases op <;> simp only [SM.Action.second,commandRank] <;> simp [second,CNumbering.move]
  all_goals rfl

private theorem cmds_eq (a : CNumbering A) (i : CNumbering I)
    (f : ℕ → ℕ → ℕ) (g : SM.Action A → Option A → Option A × TM.Move)
    (h : ∀ op top, f ((action a).equiv op).val (a.option.equiv top).val =
      ((a.option.prod CNumbering.move).equiv (g op top)).val)
    (actions : I → SM.Action A) (top : I → Option A) :
    cmds f a.size i.size ((i.arrow (action a)).equiv actions).val ((i.arrow a.option).equiv top).val =
      ((i.arrow (a.option.prod CNumbering.move)).equiv (fun x => g (actions x) (top x))).val := by
  unfold cmds
  rw [← CNumbering.encodeBase_arrow i (a.option.prod CNumbering.move) (fun x => g (actions x) (top x))]
  have range : (List.finRange i.size).map Fin.val = List.range i.size := by
    apply List.ext_getElem <;> simp
  rw [← range, CNumbering.all, List.map_map, List.map_map]
  apply congrArg (CNumbering.encodeBase ((a.size+1)*3))
  apply List.map_congr_left
  intro k _
  let x := i.equiv.symm k
  have aDigit := CNumbering.digit_arrow i (action a) actions x
  have tDigit := CNumbering.digit_arrow i a.option top x
  simp only [x, Equiv.apply_symm_apply] at aDigit tDigit
  exact (congrArg₂ f aDigit tDigit).trans (h _ _)

/-- The effective row function computes exactly `SM.toTM m`, including
halting branches in the first phase and every pending write in the second. -/
theorem row_eq (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I) (m : SM.Rule A Q I)
    (orig : ℕ × ℕ → Option (ℕ × ℕ)) (source : Sources a q i m orig)
    (s : SM.PC A Q I) (top : I → Option A) :
    row a.size q.size i.size orig (((pc a q i).equiv s).val,((i.arrow a.option).equiv top).val) =
      (SM.toTM m s top).map fun z => (((pc a q i).equiv z.1).val,
        ((i.arrow (a.option.prod CNumbering.move)).equiv z.2).val) := by
  let b := (a.size+2)^i.size
  have left (s : Q) : ((pc a q i).equiv (.inl s)).val = (q.equiv s).val := rfl
  have right (x : Q) (v : I → SM.Action A) : ((pc a q i).equiv (.inr (x,v))).val =
      q.size+(((i.arrow (action a)).equiv v).val+b*(q.equiv x).val) := rfl
  cases s with
  | inl s =>
    simp only [left, row, (q.equiv s).isLt, ↓reduceIte, SM.toTM]
    rw [source s top]
    cases m s top with
    | none => rfl
    | some z =>
      obtain ⟨x,v⟩ := z
      simp only [Option.map_some, right, Option.some.injEq, Prod.mk.injEq, b, true_and]
      exact cmds_eq a i first SM.Action.first (first_eq a) v top
  | inr z =>
    obtain ⟨x,v⟩ := z
    let r := ((i.arrow (action a)).equiv v).val
    have hr : r < b := ((i.arrow (action a)).equiv v).isLt
    have hb : 0 < b := Nat.zero_lt_of_lt hr
    have hd : (r+b*(q.equiv x).val)/b = (q.equiv x).val := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
    have he : (r+b*(q.equiv x).val)%b = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    simp only [right, row, Nat.not_lt_of_ge (Nat.le_add_right ..), ↓reduceIte, Nat.add_sub_cancel_left,
      SM.toTM, Option.map_some, left]
    change some ((r+b*(q.equiv x).val)/b, cmds second _ _ ((r+b*(q.equiv x).val)%b) _) = _
    rw [hd,he,cmds_eq a i second SM.Action.second (second_eq a) v top]

/-- Effective families of stack rows compile uniformly, with explicit arities and
row addresses for the resulting tape machines. -/
theorem compile_family {A Q I : ℕ → Type}
    (a : ∀ j, CNumbering (A j)) (q : ∀ j, CNumbering (Q j)) (i : ∀ j, CNumbering (I j))
    (m : ∀ j, SM.Rule (A j) (Q j) (I j))
    (orig : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (ha : Computable fun j => (a j).size) (hq : Computable fun j => (q j).size)
    (hi : Computable fun j => (i j).size) (ho : Computable₂ orig)
    (hs : ∀ j, Sources (a j) (q j) (i j) (m j) (orig j)) :
    let state := fun j => pc (a j) (q j) (i j)
    let letter := fun j => (a j).option
    let rows j := row (a j).size (q j).size (i j).size (orig j)
    Computable (fun j => (state j).size) ∧ Computable (fun j => (letter j).size) ∧
    Computable₂ rows ∧ ∀ j s top,
      rows j (((state j).equiv s).val,(((i j).arrow (letter j)).equiv top).val) =
        ((SM.toTM (m j)) s top).map fun z => (((state j).equiv z.1).val,
          (((i j).arrow ((letter j).prod CNumbering.move)).equiv z.2).val) := by
  have pow : Computable fun j => ((a j).size+2)^(i j).size :=
    (KernelComputableAddress.primrec_pow (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
      Primrec.snd).to_comp.comp (ha.pair hi)
  exact ⟨Primrec.nat_add.to_comp.comp hq (Primrec.nat_mul.to_comp.comp hq pow),
    Primrec.nat_add.to_comp.comp ha (Computable.const 1), computable_row ha hq hi ho,
    fun j => row_eq _ _ _ _ _ (hs j)⟩

end Generator.StackRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactRanks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact ranks of the public compactor's control and tape commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

open IntegerMultiplication CommonAlphabet CNumbering StackRows

theorem rank_public_some (b : Option Bool) : rankLetter (some b) = rankTernary b+1 := StackRows.option_some _ _

theorem rank_join (b : Public.Letter) : rankLetter b-1 = rankTernary b.join := by
  cases b with
  | none => rfl
  | some b => simp only [rank_public_some, Nat.add_sub_cancel, Option.join_some]

theorem rank_blank (d : Public.Letter) : (rankLetter d = 0) ↔ d.isNone = true := by
  cases d with
  | none => decide
  | some d => simp [rank_public_some]

theorem rank_start {A : Type} (c : Code A) :
    rankState (Compact.start c) = scanState c.width 0 0 := by
  have h : rankBuf (fun _ : Fin c.width => (none : Option Bool)) = 0 := by
    change (finFunctionFinEquiv (fun _ : Fin c.width => (0 : Fin 3))).val = 0
    simp
  exact (rank_scan _ _).trans (congrArg (fun b => scanState c.width b 0) h)

theorem store_eq {w : ℕ} (v : Letters w) (j : Fin w) (d : Option Bool) :
    storeDigit w (rankBuf v) j.val (rankTernary d) =
      rankBuf (Function.update v j d) := by
  change _ = (((CNumbering.fin w).arrow ternary).equiv (Function.update v j d)).val
  rw [← CNumbering.encodeBase_arrow (CNumbering.fin w) ternary (Function.update v j d)]
  unfold storeDigit
  apply congrArg (encodeBase 3)
  have range : (List.finRange w).map Fin.val = List.range w := by
    apply List.ext_getElem <;> simp
  rw [← range, List.map_map, CNumbering.all, List.map_map]
  apply List.map_congr_left
  intro k _
  change (if k.val = j.val then rankTernary d else digit 3 (rankBuf v) k.val) = rankTernary ((Function.update v j d) k)
  by_cases h : k=j
  · subst k
    simp
  · have hn := Fin.val_ne_of_ne h
    simp only [hn, ↓reduceIte, Function.update_of_ne h]
    exact digit_arrow (CNumbering.fin w) ternary v k

theorem operations_eq (f : Bool → Public.Letter × TM.Move) :
    ((bool.arrow (publicLetter.prod CNumbering.move)).equiv f).val =
      operations (rankLetter (f false).1) (rankLetter (f true).1)
        (CNumbering.move.equiv (f false).2).val (CNumbering.move.equiv (f true).2).val := by
  rw [← encodeBase_arrow]
  change encodeBase 12 ([false,true].map _) = _
  simp [encodeBase,Nat.ofDigits,operations, CNumbering.prod, finProdFinEquiv]
  rfl

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective row function for the public block decoder -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows

open IntegerMultiplication CommonAlphabet CNumbering
open _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Compact (ops)

private theorem addTwoZero (n : ℕ) : n+2 ≠ 0 := by omega
private theorem addTwoOne (n : ℕ) : n+2 ≠ 1 := by omega

private theorem leftRank : (CNumbering.move.equiv TM.Move.left).val = 0 := rfl
private theorem stayRank : (CNumbering.move.equiv TM.Move.stay).val = 1 := rfl
private theorem rightRank : (CNumbering.move.equiv TM.Move.right).val = 2 := rfl

private theorem command_eq (s d : Public.Letter) (i k : TM.Move) :
    ((bool.arrow (publicLetter.prod CNumbering.move)).equiv (ops (s,i) (d,k))).val =
      operations (rankLetter s) (rankLetter d) (CNumbering.move.equiv i).val (CNumbering.move.equiv k).val :=
  operations_eq _

/-- An encoded decoder first classifies a completely read ternary block. The remaining
operations only involve bounded buffer updates and the two physical tape instructions. -/
theorem row_eq {A : Type} (c : Code A) (decode : A → Option Bool) (classify : ℕ → ℕ)
    (correct : ∀ b : Letters c.width, classify (rankBuf b) = rankTernary (decode (c.dec b)))
    (s : Compact.Phase c.width) (h : Bool → Public.Letter) :
    row c.width classify (rankState s,((bool.arrow publicLetter).equiv h).val) =
      (Compact.rule c Option.join decode Public.bit Option.isNone s h).map fun z =>
        (rankState z.1, ((bool.arrow (publicLetter.prod CNumbering.move)).equiv z.2).val) := by
  have src : digit 4 ((bool.arrow publicLetter).equiv h).val 0 = rankLetter (h false) :=
    digit_arrow bool publicLetter h false
  have dst : digit 4 ((bool.arrow publicLetter).equiv h).val 1 = rankLetter (h true) :=
    digit_arrow bool publicLetter h true
  unfold row
  simp only [src,dst]
  cases s with
  | prev =>
    simp only [rank_prev, Compact.rule, ↓reduceIte, rank_blank]
    cases h true with
    | none =>
      simp [command_eq, stayRank, rightRank]
    | some v =>
      simp [command_eq, stayRank, leftRank, CommonAlphabet.first]
  | done =>
    simp [Compact.rule,rank_done]
  | scan v j =>
    let d := (h false).join
    let b := Function.update v j d
    let t := j.val + c.width*rankBuf v
    have bound : t < scanCount c.width := (((buffer c.width).prod (fin c.width)).equiv (v,j)).isLt
    have quot : t / c.width = rankBuf v := by
      rw [show t = _ from rfl, Nat.add_mul_div_left _ _ c.pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have mod : t % c.width = j.val := by simpa [t] using Nat.mod_eq_of_lt j.isLt
    have code : storeDigit c.width (rankBuf v) j.val (rankLetter (h false)-1) = rankBuf b := by
      rw [rank_join]
      exact store_eq v j d
    simp only [rank_scan, scanState]
    dsimp only [t] at bound quot mod
    simp only [addTwoZero, addTwoOne, ↓reduceIte, Nat.add_sub_cancel, bound, mod, quot, code]
    change some ((if j.val+1 < c.width then scanState _ (rankBuf b) _ else emitState _ (classify (rankBuf b))),
      operations _ _ 2 1) = _
    rw [correct]
    by_cases more : j.val+1 < c.width
    · simp [Compact.rule,atIndex,more,command_eq,rightRank,stayRank,b,d]
    · simp [Compact.rule,atIndex,more,command_eq,rightRank,stayRank,b,d]
  | emit d =>
    have bd : rankTernary d < 3 := (ternary.equiv d).isLt
    have hg : ¬scanCount c.width + rankTernary d < scanCount c.width := by omega
    simp only [rank_emit, emitState, addTwoZero, addTwoOne, ↓reduceIte,
      Nat.add_sub_cancel, hg, Nat.add_sub_cancel_left, bd]
    cases d with
    | none =>
      have zn : rankTernary none = 0 := rfl
      simp [Compact.rule,command_eq,leftRank,stayRank,zn,CommonAlphabet.first]
    | some d =>
      have nz : rankTernary (some d) ≠ 0 := by cases d <;> decide
      have rb : rankLetter (Public.bit d) = rankTernary (some d)+1 := rank_public_some _
      simp [Compact.rule,command_eq,rightRank,stayRank,rank_start,nz,rb]
  | back j =>
    have hg : ¬scanCount c.width + (3+j.val) < scanCount c.width := by omega
    have he : ¬3+j.val < 3 := by omega
    simp only [rank_back, backState,addTwoZero,addTwoOne,↓reduceIte,
      Nat.add_sub_cancel,hg,Nat.add_sub_cancel_left,he,Compact.rule,Option.map_some,
      command_eq, leftRank,stayRank]
    by_cases more : j.val+1 < c.width <;> simp [atIndex,more,backState]

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCompactOneHot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform generation of output-compactor rows for one-hot word alphabets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompactRows
open IntegerMultiplication CommonAlphabet CNumbering

theorem classify_eq {A : Type} (a : CNumbering A) (blank : A) (decode : A → Option Bool)
    (out : ℕ → ℕ) (hout : ∀ x, out (a.equiv x).val = rankTernary (decode x))
    (b : Letters a.size) :
    classify a.size (a.equiv blank).val out (rankBuf b) =
      rankTernary (decode ((oneHot a.equiv blank).dec b)) := by
  unfold classify
  have h := decodeBase_arrow_symm (fin a.size) ternary ((buffer a.size).equiv b)
  change decodeBase 3 (rankBuf b) a.size = _ at h
  simp only [buffer, Equiv.symm_apply_apply] at h
  rw [h, OneHot.decode_oneHot_all, hout]

theorem computable_classify {w blank : ℕ → ℕ} {decode : ℕ → ℕ → ℕ}
    (hw : Computable w) (hb : Computable blank) (hd : Computable₂ decode) :
    Computable₂ fun j n => classify (w j) (blank j) (decode j) n := by
  have unpack : Primrec fun p : ℕ × ℕ => decodeBase 3 p.2 p.1 :=
    primrec_decodeBase (Primrec.const 3) Primrec.snd Primrec.fst
  have digits : Computable fun p : ℕ × ℕ => decodeBase 3 p.2 (w p.1) :=
    Computable.comp (f := fun p : ℕ × ℕ => decodeBase 3 p.2 p.1)
      (g := fun p : ℕ × ℕ => (w p.1,p.2)) unpack.to_comp ((hw.comp Computable.fst).pair Computable.snd)
  have symbol : Computable fun p : ℕ × ℕ => OneHot.decode (blank p.1) (decodeBase 3 p.2 (w p.1)) :=
    OneHot.primrec_decode.to_comp.comp (hb.comp Computable.fst) digits
  change Computable fun p : ℕ × ℕ => decode p.1 (OneHot.decode (blank p.1) (decodeBase 3 p.2 (w p.1)))
  exact hd.comp Computable.fst symbol

/-- The four-letter public compactor contributes computably many states and a uniformly
computable transition table for every effective family of candidate output classifiers. -/
theorem compile_family {A : ℕ → Type} (a : ∀ j, CNumbering (A j)) (blank : ∀ j, A j)
    (decode : ∀ j, A j → Option Bool) (out : ℕ → ℕ → ℕ)
    (ha : Computable fun j => (a j).size)
    (hb : Computable fun j => ((a j).equiv (blank j)).val) (hd : Computable₂ out)
    (hout : ∀ j x, out j ((a j).equiv x).val = rankTernary (decode j x)) :
    let code := fun j => oneHot (a j).equiv (blank j)
    let rows := fun j => row (a j).size (classify (a j).size ((a j).equiv (blank j)).val (out j))
    Computable (fun j => (compact (a j).size).size) ∧ Computable₂ rows ∧ ∀ j s top,
      rows j (rankState s,((bool.arrow publicLetter).equiv top).val) =
        (Compact.rule (code j) Option.join (decode j) Public.bit Option.isNone s top).map fun z =>
          (rankState z.1,((bool.arrow (publicLetter.prod CNumbering.move)).equiv z.2).val) := by
  have arity : Primrec fun w : ℕ => 3^w*w + (3+w) + 2 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (KernelComputableAddress.primrec_pow (Primrec.const 3) Primrec.id) Primrec.id)
      (Primrec.nat_add.comp (Primrec.const 3) Primrec.id)) (Primrec.const 2)
  exact ⟨arity.to_comp.comp ha, computable_row ha (computable_classify ha hb hd),
    fun j => row_eq _ _ _ (classify_eq (a j) (blank j) (decode j) (out j) (hout j))⟩

end Generator.CompactRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExpandFormula
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition formulas for public input expansion -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.ExpandRows
open CommonAlphabet.CNumbering

private theorem compIf {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X → Prop} [DecidablePred p] {f g : X → Y} (h : Computable fun x => decide (p x))
    (hf : Computable f) (hg : Computable g) : Computable fun x => if p x then f x else g x :=
  (Computable.cond h hf hg).of_eq fun _ => by simp

private theorem compCommands {X : Type} [Primcodable X] {s d a b : X → ℕ}
    (hs : Computable s) (hd : Computable d) (ha : Computable a) (hb : Computable b) :
    Computable fun x => commands (s x) (d x) (a x) (b x) :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp ha (Primrec.nat_mul.to_comp.comp
    (Computable.const 3) hs)) (Primrec.nat_mul.to_comp.comp (Computable.const 12)
      (Primrec.nat_add.to_comp.comp hb (Primrec.nat_mul.to_comp.comp (Computable.const 3) hd)))

private theorem compDigit (k : ℕ) : Computable fun n => digit 4 n k :=
  (primrec_digit (Primrec.const 4) Primrec.id (Primrec.const k)).to_comp

private theorem compEmbed : Computable embedDigit :=
  compIf (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)) (Computable.const 0)
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))

theorem computable_row {size w bit0 bit1 sep : ℕ → ℕ} {enc : ℕ → ℕ × ℕ → ℕ}
    (ha : Computable size) (hw : Computable w) (hb₀ : Computable bit0) (hb₁ : Computable bit1)
    (hs : Computable sep) (he : Computable₂ enc) :
    Computable₂ (fun j => row (size j) (w j) (bit0 j) (bit1 j) (sep j) (enc j)) := by
  let X := ℕ × (ℕ × ℕ)
  let q (v : X) := v.2.1
  let src (v : X) := digit 4 v.2.2 0
  let dst (v : X) := digit 4 v.2.2 1
  have hq : Computable q := Computable.fst.comp Computable.snd
  have src' : Computable src := (compDigit 0).comp (Computable.snd.comp Computable.snd)
  have dst' : Computable dst := (compDigit 1).comp (Computable.snd.comp Computable.snd)
  let b (v : X) := size v.1 * w v.1
  let p (v : X) := q v - 3
  have hw' : Computable fun v : X => w v.1 := hw.comp Computable.fst
  have b' : Computable b := Primrec.nat_mul.to_comp.comp (ha.comp Computable.fst) hw'
  have p' : Computable p := Primrec.nat_sub.to_comp.comp hq (Computable.const 3)
  let parsed (v : X) := if src v=1 then sep v.1 else if src v=2 then bit0 v.1 else bit1 v.1
  have parsed' : Computable parsed :=
    compIf (Primrec.eq.decide.to_comp.comp src' (Computable.const 1)) (hs.comp Computable.fst)
      (compIf (Primrec.eq.decide.to_comp.comp src' (Computable.const 2))
        (hb₀.comp Computable.fst) (hb₁.comp Computable.fst))
  have div' := Primrec.nat_div.to_comp.comp p' hw'
  have mod' := Primrec.nat_mod.to_comp.comp p' hw'
  have increment := Primrec.nat_add.to_comp.comp hq (Computable.const 1)
  have nextEmit : Computable fun v : X => if p v % w v.1+1 < w v.1 then q v+1 else 0 :=
    compIf (Primrec.nat_lt.decide.to_comp.comp (Primrec.nat_add.to_comp.comp mod' (Computable.const 1))
      hw') increment (Computable.const 0)
  have nextSkip : Computable fun v : X => if p v-b v+1 < w v.1 then q v+1 else 1 :=
    compIf (Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_sub.to_comp.comp p' b') (Computable.const 1)) hw')
      increment (Computable.const 1)
  have read0 := Primrec.eq.decide.to_comp.comp src' (Computable.const 0)
  let act (x s d : ℕ) (v : X) := some (x, commands (src v) (dst v) s d)
  have act' (x s d : ℕ) : Computable (act x s d) :=
    Computable.option_some.comp ((Computable.const x).pair (compCommands src' dst'
      (Computable.const s) (Computable.const d)))
  exact compIf (Primrec.eq.decide.to_comp.comp hq (Computable.const 0))
    (compIf read0 (act' 1 0 1)
      (Computable.option_some.comp ((Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
        hw' parsed') (Computable.const 3)).pair (compCommands src' dst' (Computable.const 2) (Computable.const 1)))))
    (compIf (Primrec.eq.decide.to_comp.comp hq (Computable.const 1))
      (compIf read0 (act' 2 2 1)
        (Computable.option_some.comp ((Primrec.nat_add.to_comp.comp b' (Computable.const 3)).pair
          (compCommands src' dst' (Computable.const 0) (Computable.const 1)))))
      (compIf (Primrec.eq.decide.to_comp.comp hq (Computable.const 2)) (Computable.const none)
        (compIf (Primrec.nat_lt.decide.to_comp.comp p' b')
          (Computable.option_some.comp (nextEmit.pair (compCommands src'
            (compEmbed.comp (he.comp Computable.fst (div'.pair mod'))) (Computable.const 1) (Computable.const 2))))
          (Computable.option_some.comp (nextSkip.pair (compCommands src' dst' (Computable.const 1) (Computable.const 0)))))))

end Generator.ExpandRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExpandRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Pipeline.digit_emb _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the computed input-expansion rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.ExpandRows

open CommonAlphabet IntegerMultiplication
open CNumbering (publicLetter bool ternary move)
variable {A : Type}

private theorem opt_none {G : Type} (g : CNumbering G) : (g.option.equiv none).val = 0 := by
  change ((finSuccEquiv g.size).symm none).val = 0
  simp

private theorem opt_some {G : Type} (g : CNumbering G) (x : G) :
    (g.option.equiv (some x)).val = (g.equiv x).val+1 := by
  change ((finSuccEquiv g.size).symm (some (g.equiv x))).val = _
  simp

@[simp] theorem scan_rank (a : CNumbering A) (w : ℕ) : ((a.expand w).equiv .scan).val = 0 :=
  opt_none _

@[simp] theorem back_rank (a : CNumbering A) (w : ℕ) : ((a.expand w).equiv .back).val = 1 := by
  change ((body a w).option.option.option.equiv (some none)).val = _
  rw [opt_some,opt_none]

@[simp] theorem done_rank (a : CNumbering A) (w : ℕ) : ((a.expand w).equiv .done).val = 2 := by
  change ((body a w).option.option.option.equiv (some (some none))).val = _
  rw [opt_some,opt_some,opt_none]

@[simp] theorem emit_rank (a : CNumbering A) (w : ℕ) (x : A) (k : Fin w) :
    ((a.expand w).equiv (.emit x k)).val = k.val+w*(a.equiv x).val+3 := by
  change ((body a w).option.option.option.equiv (some (some (some (.inl (x,k)))))).val = _
  rw [opt_some,opt_some,opt_some]
  rfl

@[simp] theorem skip_rank (a : CNumbering A) (w : ℕ) (k : Fin w) :
    ((a.expand w).equiv (.skip k)).val = a.size*w+k.val+3 := by
  change ((body a w).option.option.option.equiv (some (some (some (.inr k))))).val = _
  rw [opt_some,opt_some,opt_some]
  rfl

theorem size_eq (a : CNumbering A) (w : ℕ) : (a.expand w).size = a.size*w+w+3 := rfl

private theorem srcRanks : (publicLetter.equiv none).val = 0 ∧
    (publicLetter.equiv (some none)).val = 1 ∧
    (publicLetter.equiv (some (some false))).val = 2 ∧
    (publicLetter.equiv (some (some true))).val = 3 := ⟨rfl,rfl,rfl,rfl⟩

private theorem pair_commands (s d : Public.Letter) (a b : TM.Move) :
    ((bool.arrow (publicLetter.prod move)).equiv (Expand.pair (s,a) (d,b))).val =
    commands (publicLetter.equiv s).val (publicLetter.equiv d).val (move.equiv a).val (move.equiv b).val := by
  rw [← CNumbering.encodeBase_arrow, show bool.all = [false,true] from rfl]
  change CNumbering.encodeBase 12 [((move.equiv a).val+3*(publicLetter.equiv s).val),
    ((move.equiv b).val+3*(publicLetter.equiv d).val)] = _
  simp [CNumbering.encodeBase, Nat.ofDigits, commands]

private theorem emb_rank (d : Option Bool) :
    (publicLetter.equiv (Public.emb d)).val = embedDigit (ternary.equiv d).val := by
  rcases d with _ | (_ | _) <;> rfl

private theorem row_read (size w b₀ b₁ sep : ℕ) (enc : ℕ × ℕ → ℕ)
    (q : ℕ) (r : Bool → Public.Letter) :
    row size w b₀ b₁ sep enc (q,((bool.arrow publicLetter).equiv r).val) =
      rowCore size w b₀ b₁ sep enc q (publicLetter.equiv (r false)).val (publicLetter.equiv (r true)).val := by
  exact congrArg₂ (rowCore size w b₀ b₁ sep enc q) (CNumbering.digit_arrow bool publicLetter r false)
    (CNumbering.digit_arrow bool publicLetter r true)

/-- Every computed instruction gives the transition of the physical two-tape expander.
The numerical encoder is required to agree on the source letters and block positions. -/
theorem row_eq (a : CNumbering A) (c : Code A) (varBit : Bool → A) (varSep : A)
    (enc : ℕ × ℕ → ℕ) (hc : ∀ (x : A) (k : Fin c.width),
      enc ((a.equiv x).val,k.val) = (ternary.equiv (c.enc x k)).val)
    (q : Expand.Phase A c.width) (r : Bool → Public.Letter) :
    row a.size c.width (a.equiv (varBit false)).val (a.equiv (varBit true)).val (a.equiv varSep).val enc
      (((a.expand c.width).equiv q).val, ((bool.arrow publicLetter).equiv r).val) =
    (Expand.rule c (Public.parse varBit varSep) Public.emb q r).map (fun z =>
      (((a.expand c.width).equiv z.1).val, ((bool.arrow (publicLetter.prod move)).equiv z.2).val)) := by
  rw [row_read]
  have hnon : 0 < c.width := c.pos
  cases q with
  | scan =>
    rw [scan_rank a c.width]
    rcases h : r false with _ | ( _ | (_ | _)) <;>
      simp [rowCore, Expand.rule, h, Public.parse, pair_commands, first, srcRanks] <;> rfl
  | back =>
    rw [back_rank a c.width]
    rcases h : r false with _ | ( _ | (_ | _)) <;>
      simp [rowCore, Expand.rule, h, Public.parse, pair_commands, first,srcRanks] <;> rfl
  | done => rw [done_rank a c.width]; rfl
  | skip k =>
    have above : ¬ a.size*c.width+k.val < a.size*c.width := by omega
    simp only [skip_rank,rowCore,Nat.add_sub_cancel_right,Nat.add_sub_cancel_left,above,↓reduceIte]
    simp [Expand.rule,atIndex,pair_commands]
    split <;>
      simp [add_assoc] <;> rfl
  | emit x k =>
    let z := (a.equiv x).val
    have hz := (a.equiv x).isLt
    have below : k.val+c.width*z < a.size*c.width := by
      calc
        _ < c.width+c.width*z := Nat.add_lt_add_right k.isLt _
        _ = (z+1)*c.width := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hz
    have hd : (k.val+c.width*z)/c.width = z := by
      rw [Nat.add_mul_div_left _ _ hnon,Nat.div_eq_of_lt k.isLt,Nat.zero_add]
    have hm : (k.val+c.width*z)%c.width = k.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    simp only [emit_rank,rowCore,Nat.add_sub_cancel_right]
    simp [z] at below hd hm
    simp [below,hd,hm,hc,Expand.rule,atIndex,pair_commands,emb_rank]
    split <;>
      simp [add_assoc] <;> first | rfl | exact ⟨by omega,rfl⟩

/-- One-hot block expansion has uniformly computable rows whenever the source alphabet
cardinality and the four distinguished source-letter ranks are computable. -/
theorem oneHot_family {T : ℕ → Type} (a : ∀ j, CNumbering (T j))
    (bit : ∀ j, Bool → T j) (sep blank : ∀ j, T j)
    (ha : Computable fun j => (a j).size)
    (hb₀ : Computable fun j => ((a j).equiv (bit j false)).val)
    (hb₁ : Computable fun j => ((a j).equiv (bit j true)).val)
    (hs : Computable fun j => ((a j).equiv (sep j)).val)
    (hblank : Computable fun j => ((a j).equiv (blank j)).val) :
    let codec j := oneHot (a j).equiv (blank j)
    let states j := (a j).expand (codec j).width
    ∃ rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ), Computable (fun j => (states j).size) ∧
      Computable₂ rows ∧ ∀ j q r,
      rows j (((states j).equiv q).val,((bool.arrow publicLetter).equiv r).val) =
        (Expand.rule (codec j) (Public.parse (bit j) (sep j)) Public.emb q r).map (fun z =>
          (((states j).equiv z.1).val,((bool.arrow (publicLetter.prod move)).equiv z.2).val)) := by
  let enc (j : ℕ) (p : ℕ × ℕ) := OneHot.encode p.1 ((a j).equiv (blank j)).val p.2
  have he : Computable₂ enc := OneHot.computable_encode (Computable.fst.comp Computable.snd)
    (hblank.comp Computable.fst) (Computable.snd.comp Computable.snd)
  have size : Computable fun j => ((a j).expand (a j).size).size := by
    simp only [size_eq]
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha ha) ha) (Computable.const 3)
  refine ⟨_, size, computable_row ha ha hb₀ hb₁ hs he, ?_⟩
  intro j
  exact row_eq (a j) (oneHot (a j).equiv (blank j)) (bit j) (sep j) (enc j)
    (OneHot.encode_oneHot (a j).equiv (blank j))

end Generator.ExpandRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorReadStart
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computability of the entry address of the alphabet simulator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Phase

open CommonAlphabet

variable {A Q : ℕ → Type} {I : Type}
variable (a : ∀ x, CNumbering (A x)) (q : ∀ x, CNumbering (Q x)) (i : CNumbering I)
variable (ha : Computable fun x => (a x).size) (hq : Computable fun x => (q x).size)
variable (c : ∀ x, Code (A x)) (hw : Computable fun x => (c x).width)
local notation "num" => fun x => CNumbering.controller (a x) (q x) i (Code.width (c x))
local notation "p" => states a q i (fun x => Code.width (c x)) (ha := ha) (hq := hq) (hw := hw)

include ha hq hw in
/-- All counters begin at zero and every read buffer contains the blank trit.
The entry address is computable even when each source family member uses a
different alphabet and a different block length. -/
theorem readStart_rank (entry : ∀ x, Q x) (he : Computable fun x => ((q x).equiv (entry x)).val) :
    Computable fun x => ((num x).equiv (readStart (c x) (entry x))).val := by
  have empty : Computable fun x => List.replicate i.size (List.replicate (c x).width (0:ℕ)) :=
    computable_replicate (Computable.const _) (computable_replicate hw (Computable.const _))
  have data : Computable fun x => read ((q x).equiv (entry x)).val
      (List.replicate i.size (List.replicate (c x).width 0)) 0 :=
    Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInl.comp
      (he.pair (empty.pair (Computable.const 0)))))
  apply ((p).encode_eff.comp Computable.id data).of_eq
  intro x
  rw [← (p).encode_view x (readStart (c x) (entry x)),states_view]
  change _ = (p).encode x (read _ (i.all.map fun _ =>
    (List.finRange (c x).width).map fun _ => (0:ℕ)) 0)
  simp [CNumbering.all, Function.comp_def]

end Generator.Phase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transition rows under a fixed physical tape route

A routed read vector is restricted to its active coordinates. Each action
on an inactive tape writes back that coordinate's read symbol and keeps its
head still. Both operations on tuple ranks are fixed finite tables, also
when the original control varies with the candidate index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Routing

open CommonAlphabet IntegerMultiplication TM

variable {G H A I J : Type}

theorem lookup₂_rank (g : CNumbering G) (h : CNumbering H) (f : G → H → ℕ) (x : G) (y : H) :
    lookup₂ g h f (g.equiv x).val (h.equiv y).val = f x y := by
  simp [lookup₂,List.getD_eq_getElem?_getD]

theorem primrec_lookup₂ (g : CNumbering G) (h : CNumbering H) (f : G → H → ℕ) :
    Primrec₂ (lookup₂ g h f) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Primrec.const _) Primrec.fst) Primrec.snd

variable (r : Pipeline.Route I J) (a : CNumbering A) (i : CNumbering I) (k : CNumbering J)

theorem computable_rows (localRows : Rows) (h : Computable₂ localRows) :
    Computable₂ (rows r a i k localRows) := by
  have restricted : Computable (restrictRead r a i k) := (primrec_lookup _ _).to_comp
  have extended : Computable₂ (extendAction r a i k) := (primrec_lookup₂ _ _ _).to_comp
  exact Computable.option_map (h.comp Computable.fst
    ((Computable.fst.comp Computable.snd).pair (restricted.comp (Computable.snd.comp Computable.snd))))
    ((Computable.fst.comp Computable.snd).pair (extended.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.snd)))

/-- The computed row is exactly the action emitted by the physical routed
machine at every legal state and tuple of head symbols. -/
theorem rows_correct {Q : ℕ → Type} (localRows : Rows) (q : ∀ j, CNumbering (Q j))
    (m : ∀ j, Rule A (Q j) I)
    (correct : ∀ j s read, localRows j (((q j).equiv s).val, ((i.arrow a).equiv read).val) =
      (m j s read).map fun p => (((q j).equiv p.1).val, ((i.arrow (a.prod CNumbering.move)).equiv p.2).val))
    (j : ℕ) (s : Q j) (read : J → A) :
    rows r a i k localRows j (((q j).equiv s).val,((k.arrow a).equiv read).val) =
      (r.rule (m j) s read).map fun p =>
        (((q j).equiv p.1).val, ((k.arrow (a.prod CNumbering.move)).equiv p.2).val) := by
  simp only [rows,restrictRead,lookup_rank,correct,Pipeline.Route.rule,Option.map_map]
  cases v : m j s (read ∘ r.index) with
  | none => rfl
  | some cmd =>
    obtain ⟨state,op⟩ := cmd
    simp [extendAction,lookup₂_rank]

end Generator.Routing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorAlignRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows of the output-head alignment wrapper -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Alignment

open CommonAlphabet IntegerMultiplication TM Routing

variable {A I : Type} (a : CNumbering A) (i : CNumbering I)

private theorem run_rank {Q : Type} (q : CNumbering Q) (s : Q) (b : Bool) :
    (q.align.equiv (.run s b)).val = runTag (q.equiv s).val (bval b) := rfl
private theorem rewind_rank {Q : Type} (q : CNumbering Q) (b : Bool) :
    (q.align.equiv (.rewind b)).val = unwindTag q.size (bval b) := rfl

private theorem signedRead_rank (r : Option I → A) (b : Bool) :
    signedRead ((Reads a i).equiv r).val (bval b) =
      (((Reads a i).prod CNumbering.bool).equiv (r,b)).val := rfl

variable [DecidableEq I] [DecidableEq A] (out : I) (blank marker : A)

theorem rows_correct {Q : ℕ → Type} (q : ∀ j, CNumbering (Q j)) (entry : ∀ j, Q j)
    (m : ∀ j, Rule A (Q j) I) (orig : Rows)
    (correct : ∀ j s r, orig j (((q j).equiv s).val, ((i.arrow a).equiv r).val) =
      (m j s r).map fun z => (((q j).equiv z.1).val, ((OldOps a i).equiv z.2).val))
    (j : ℕ) (s : Align.Phase (Q j)) (r : Option I → A) :
    rows a i out blank marker (fun t => (q t).size) (fun t => ((q t).equiv (entry t)).val) orig
      j (((q j).align.equiv s).val, ((Reads a i).equiv r).val) =
      (Align.rule out blank marker (entry j) (m j) s r).map fun z =>
        (((q j).align.equiv z.1).val, ((Ops a i).equiv z.2).val) := by
  cases s with
  | boot => simp only [rows, show ((q j).align.equiv .boot).val = 0 from rfl, ↓reduceIte,
                       booting, lookup_rank, Align.rule, Option.map_some]; rfl
  | done => rfl
  | rewind b =>
    have hb : bval b < 2 := (CNumbering.bool.equiv b).isLt
    have h0 : unwindTag (q j).size (bval b) ≠ 0 := by unfold unwindTag; omega
    have h1 : unwindTag (q j).size (bval b) ≠ 1 := by unfold unwindTag; omega
    have hu : (unwindTag (q j).size (bval b) - 2) / 2 = (q j).size := by unfold unwindTag; omega
    have hv : (unwindTag (q j).size (bval b) - 2) % 2 = bval b := by unfold unwindTag; omega
    simp only [rows, rewind_rank, h0,h1,hu,hv,Nat.lt_irrefl,↓reduceIte,signedRead_rank,
      unwindAction,tagged,lookup_rank,Align.rule]
    by_cases h : r none = marker <;> simp [h,rewind_rank,show ((q j).align.equiv .done).val = 1 from rfl]
    rfl
  | run s b =>
    have hb : bval b < 2 := (CNumbering.bool.equiv b).isLt
    let k := ((q j).equiv s).val
    have hk : k < (q j).size := ((q j).equiv s).isLt
    have h0 : runTag k (bval b) ≠ 0 := by unfold runTag; omega
    have h1 : runTag k (bval b) ≠ 1 := by unfold runTag; omega
    have hu : (runTag k (bval b) - 2) / 2 = k := by unfold runTag; omega
    have hv : (runTag k (bval b) - 2) % 2 = bval b := by unfold runTag; omega
    dsimp only [k] at h0 h1 hu hv hk
    simp only [rows,run_rank,h0,h1,hu,hv,hk,↓reduceIte,readOld,lookup_rank,signedRead_rank]
    rw [correct]
    cases h : m j s (fun u => r (some u)) with
    | none =>
      simp [Align.rule,h,rewind_rank,staying,lookup_rank]
      rfl
    | some z =>
      obtain ⟨q',o⟩ := z
      simp [Align.rule,h,run_rank,newSign,newAction,lookup₂_rank]

private theorem ifDec {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X → Prop} [DecidablePred p] {f g : X → Y}
    (hp : Computable fun x => decide (p x)) (hf : Computable f) (hg : Computable g) :
    Computable fun x => if p x then f x else g x :=
  (Computable.cond hp hf hg).of_eq fun x => by by_cases h : p x <;> simp [h]

private theorem primrec_runTag : Primrec₂ runTag :=
  Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)) (Primrec.const 2)

private theorem primrec_unwindTag : Primrec₂ unwindTag :=
  Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp Primrec.fst (Primrec.const 2)) Primrec.snd) (Primrec.const 2)

theorem computable_rows {size entry : ℕ → ℕ} {orig : Rows}
    (hs : Computable size) (he : Computable entry) (ho : Computable₂ orig) :
    Computable₂ (rows a i out blank marker size entry orig) := by
  let X := ℕ × ℕ × ℕ
  let j (v : X) := v.1
  let p (v : X) := v.2.1
  let r (v : X) := v.2.2
  let k (v : X) := (p v-2)/2
  let b (v : X) := (p v-2)%2
  let rb (v : X) := signedRead (r v) (b v)
  have hj : Computable j := Computable.fst
  have hp : Computable p := Computable.fst.comp Computable.snd
  have hr : Computable r := Computable.snd.comp Computable.snd
  have sub := Primrec.nat_sub.to_comp.comp hp (Computable.const 2)
  have hk : Computable k := Primrec.nat_div.to_comp.comp sub (Computable.const 2)
  have hb : Computable b := Primrec.nat_mod.to_comp.comp sub (Computable.const 2)
  have hrb : Computable rb := Primrec.nat_add.to_comp.comp hb (Primrec.nat_mul.to_comp.comp (Computable.const 2) hr)
  have hsize := hs.comp hj
  have uw := primrec_unwindTag.to_comp.comp hsize hb
  let rop := newAction a i out marker
  let rsign := newSign a i out marker
  have ops : Computable₂ rop := (primrec_lookup₂ _ _ _).to_comp
  have sgn : Computable₂ rsign := (primrec_lookup₂ _ _ _).to_comp
  have old := ho.comp hj (hk.pair ((primrec_lookup _ _).to_comp.comp hr :
    Computable fun v => readOld a i (r v)))
  change Computable fun v : X => if p v = 0 then _ else if p v = 1 then _ else if k v < size (j v) then _ else _
  apply ifDec (Primrec.eq.decide.to_comp.comp hp (Computable.const 0))
  · exact Computable.option_some.comp ((primrec_runTag.to_comp.comp (he.comp hj) (Computable.const 0)).pair
      ((primrec_lookup _ _).to_comp.comp hr))
  apply ifDec (Primrec.eq.decide.to_comp.comp hp (Computable.const 1)) (Computable.const none)
  apply ifDec (Primrec.nat_lt.decide.to_comp.comp hk hsize)
  · apply Computable.option_some.comp
    apply Computable.option_getD (Computable.option_map old ?_)
    · exact uw.pair ((primrec_lookup _ _).to_comp.comp hr)
    · exact (primrec_runTag.to_comp.comp (Computable.fst.comp Computable.snd)
        (sgn.comp (hrb.comp Computable.fst) (Computable.snd.comp Computable.snd))).pair
        (ops.comp (hrb.comp Computable.fst) (Computable.snd.comp Computable.snd))
  · apply Computable.option_some.comp
    apply Computable.pair
    · exact ifDec (Primrec.eq.decide.to_comp.comp ((primrec_lookup _ _).to_comp.comp hr)
        (Computable.const 1)) (Computable.const 1) uw
    · exact (primrec_lookup _ _).to_comp.comp hrb

end Generator.Alignment

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSequenceRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform transition rows for physical sequencing and alphabet extension -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace EffectiveRows
variable {A I J : Type} {Q R : ℕ → Type}
variable {a : CNumbering A} {i : CNumbering I} {q : ∀ j, CNumbering (Q j)}
  {r : ∀ j, CNumbering (R j)} {m : ∀ j, Rule A (Q j) I} {n : ∀ j, Rule A (R j) I}

theorem route (h : EffectiveRows a i q m) (θ : Pipeline.Route I J) (k : CNumbering J) :
    EffectiveRows a k q (fun j => θ.rule (m j)) := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨Routing.rows θ a i k f,Routing.computable_rows _ _ _ _ _ hf,
    Routing.rows_correct θ a i k f q m hf'⟩

set_option maxHeartbeats 1200000 in
theorem computable_sequence (count entry : ℕ → ℕ) (f g : Routing.Rows)
    (hc : Computable count) (he : Computable entry) (hf : Computable₂ f) (hg : Computable₂ g) :
    Computable₂ (sequence a i count entry f g) := by
  let X := ℕ × (ℕ × ℕ)
  have idx : Computable (fun x : X => x.1) := Computable.fst
  have state : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
  have read : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have num := hc.comp idx
  have held : Computable (holdRank a i) := (Routing.primrec_lookup _ _).to_comp
  have fallback : Computable fun x : X => (count x.1 + entry x.1, holdRank a i x.2.2) :=
    (Primrec.nat_add.to_comp.comp num (he.comp idx)).pair (held.comp read)
  have firstPhase : Computable fun x : X => some ((f x.1 x.2).getD (count x.1 + entry x.1, holdRank a i x.2.2)) :=
    Computable.option_some.comp (Computable.option_getD hf fallback)
  have call : Computable fun x : X => g x.1 (x.2.1-count x.1,x.2.2) :=
    hg.comp idx ((Primrec.nat_sub.to_comp.comp state num).pair read)
  have shift : Computable₂ fun (x : X) (z : ℕ × ℕ) => (count x.1+z.1,z.2) :=
    (Primrec.nat_add.to_comp.comp (num.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)
  exact (Computable.cond (Primrec.nat_lt.decide.to_comp.comp state num) firstPhase
    (Computable.option_map call shift)).to₂

theorem seq (left : EffectiveRows a i q m) (right : EffectiveRows a i r n)
    (size : Computable fun j => (q j).size) (entry : ∀ j, R j)
    (he : Computable fun j => ((r j).equiv (entry j)).val) :
    EffectiveRows a i (fun j => (q j).sum (r j)) (fun j => TapeSequence.rule (m j) (n j) (entry j)) := by
  obtain ⟨f,hf,fc⟩ := left
  obtain ⟨g,hg,gc⟩ := right
  refine ⟨sequence a i _ _ f g, computable_sequence _ _ _ _ size he hf hg, ?_⟩
  intro j s h
  cases s with
  | inl x =>
    have sx : (((q j).sum (r j)).equiv (.inl x)).val = ((q j).equiv x).val := rfl
    simp only [sequence,sx,((q j).equiv x).isLt,decide_true,Bool.cond_true,fc,TapeSequence.rule]
    cases run : m j x h with
    | none => simp [holdRank,Routing.lookup_rank]; rfl
    | some z => rfl
  | inr x =>
    have sx : (((q j).sum (r j)).equiv (.inr x)).val = (q j).size + ((r j).equiv x).val := rfl
    simp only [sequence,sx,Nat.not_lt_of_ge (Nat.le_add_right _ _),decide_false,Bool.cond_false,
      Nat.add_sub_cancel_left,gc,TapeSequence.rule]
    cases n j x h <;> rfl

/-- A fixed change of tape alphabet pre- and postcomposes the packed transition with
two fixed lookup tables on the read and action tuple ranks. -/
theorem commonBlank [DecidableEq A] (a' : CNumbering (Option A)) (blank : I → A)
    (eff : EffectiveRows a i q m) :
    EffectiveRows a' i q (fun j => Uniform.CommonBlank.rule blank (m j)) := by
  obtain ⟨f,hf,fc⟩ := eff
  let read : ℕ → ℕ := Routing.lookup (i.arrow a') (fun h =>
    ((i.arrow a).equiv fun k => (h k).getD (blank k)).val)
  let write : ℕ → ℕ := Routing.lookup (i.arrow (a.prod CNumbering.move)) (fun o =>
    ((i.arrow (a'.prod CNumbering.move)).equiv
      (fun k => (Uniform.CommonBlank.encode (blank k) (o k).1,(o k).2))).val)
  have hr : Computable read := (Routing.primrec_lookup _ _).to_comp
  have hw : Computable write := (Routing.primrec_lookup _ _).to_comp
  let ev (j : ℕ) (p : ℕ × ℕ) := (f j (p.1,read p.2)).map (fun z => (z.1,write z.2))
  refine ⟨ev,?_,?_⟩
  · exact Computable.option_map (hf.comp Computable.fst ((Computable.fst.comp Computable.snd).pair
      (hr.comp (Computable.snd.comp Computable.snd))))
      ((Computable.fst.comp Computable.snd).pair (hw.comp (Computable.snd.comp Computable.snd)))
  · intro j s h
    simp only [ev,read,Routing.lookup_rank,fc,Uniform.CommonBlank.rule]
    cases m j s (fun k => (h k).getD (blank k)) with
    | none => rfl
    | some z => simp [write,Routing.lookup_rank]

end EffectiveRows
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPipelineRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single computably generated ROM for consecutive public input, execution and output -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace PipelineRows

theorem compact_entry {A : Type} (c : Code A) :
    ((CNumbering.compact c.width).equiv (Compact.start c)).val = 2 := by
  have h : (finFunctionFinEquiv (fun _ : Fin c.width => (0 : Fin 3))).val = 0 := by
    rw [finFunctionFinEquiv_apply]
    simp
  change (0 + c.width*(finFunctionFinEquiv (fun _ : Fin c.width => (0 : Fin 3))).val)+1+1 = 2
  rw [h,Nat.mul_zero,Nat.zero_add]

variable {A Q : ℕ → Type} {I : Type} [DecidableEq I]
variable (a : ∀ j, CNumbering (A j)) (q : ∀ j, CNumbering (Q j)) (i : CNumbering I)
variable (c : ∀ j, Code (A j)) (srcBit : ∀ j, Bool → A j) (srcSep : ∀ j, A j)
    (decode : ∀ j, A j → Option Bool) (inp out : I) (m : ∀ j, Rule Public.Letter (Q j) I)
    (entry : ∀ j, Q j)

theorem computable_expand_size (ha : Computable fun j => (a j).size)
    (hw : Computable fun j => (c j).width) :
    Computable fun j => (CNumbering.expand (a j) (c j).width).size :=
  Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha hw) hw)))

theorem computable_compact_size (hw : Computable fun j => (c j).width) :
    Computable fun j => (CNumbering.compact (c j).width).size :=
  Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp ((KernelComputableAddress.primrec_pow (Primrec.const 3) (Primrec.id (α := ℕ))).to_comp.comp hw) hw)
    (Primrec.nat_add.to_comp.comp (Computable.const 3) hw)))

theorem computable_align_size (hq : Computable fun j => (q j).size) :
    Computable fun j => (q j).align.size :=
  Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp hq (Computable.const 2)) (Computable.const 2)))

/-- The numerical transition of the whole public shell follows from its three local
transitions. All inactive tapes and both charged handoffs are part of that transition. -/
theorem effective_pipeline (ha : Computable fun j => (a j).size)
    (hq : Computable fun j => (q j).size) (hw : Computable fun j => (c j).width)
    (he : Computable fun j => ((q j).equiv (entry j)).val)
    (expand : EffectiveRows CNumbering.publicLetter CNumbering.bool
      (fun j => CNumbering.expand (a j) (c j).width)
      (fun j => Expand.rule (c j) (Public.parse (srcBit j) (srcSep j)) Public.emb))
    (middle : EffectiveRows CNumbering.publicLetter i q m)
    (compact : EffectiveRows CNumbering.publicLetter CNumbering.bool (fun j => CNumbering.compact (c j).width)
      (fun j => Compact.rule (c j) Pipeline.digit (decode j) Public.bit Option.isNone)) :
    EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i)
      (fun j => CNumbering.pipeline (a j) (q j) (c j).width)
      (fun j => Pipeline.machine (c j) (srcBit j) (srcSep j) (decode j) inp out (m j) (entry j)) := by
  let tape := CNumbering.publicIndex i
  have xs := computable_expand_size a c ha hw
  have first := (expand.route (Pipeline.inputRoute inp) tape).seq
    (middle.route (Pipeline.coreRoute I) tape) xs entry he
  have total := Primrec.nat_add.to_comp.comp xs hq
  exact first.seq (compact.route (Pipeline.outputRoute out) tape) total (fun j => Compact.start (c j))
    ((Computable.const 2).of_eq fun j => (compact_entry (c j)).symm)

end PipelineRows
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSourceProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform ROM generation for a machine with physical public input and output -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace EffectiveRows

/-- Extend every row with the folded distance tape and its return-to-origin transitions. -/
theorem align {A I : Type} {Q : ℕ → Type} [DecidableEq A] [DecidableEq I]
    {a : CNumbering A} {i : CNumbering I} {q : ∀ j, CNumbering (Q j)}
    {m : ∀ j, Rule A (Q j) I} (base : EffectiveRows a i q m)
    (out : I) (blank marker : A) (entry : ∀ j, Q j)
    (size : Computable fun j => (q j).size) (start : Computable fun j => ((q j).equiv (entry j)).val) :
    EffectiveRows a i.option (fun j => (q j).align)
      (fun j => Align.rule out blank marker (entry j) (m j)) := by
  obtain ⟨f,hf,hm⟩ := base
  exact ⟨Alignment.rows a i out blank marker _ _ f,
    Alignment.computable_rows a i out blank marker size start hf,
    Alignment.rows_correct a i out blank marker q entry m f hm⟩

end EffectiveRows

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective four-letter machine installation from arbitrary numbered source machines -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.PublicProgram
open CommonAlphabet IntegerMultiplication TM

theorem decode_blank {A : Type} (a : CNumbering A) (bit : Bool → A) (b : A)
    (hb : ∀ v, b ≠ bit v) : decode a bit b = none := by simp [decode, hb]

theorem decode_bit {A : Type} (a : CNumbering A) (bit : Bool → A)
    (h : bit false ≠ bit true) (b : Bool) : decode a bit (bit b) = some b := by
  cases b <;> simp [decode,Ne.symm h]

private theorem bitRank_eq {A : Type} (a : CNumbering A) (bit : Bool → A) (x : A) :
    bitRank (a.equiv (bit false)).val (a.equiv (bit true)).val (a.equiv x).val =
      (CNumbering.ternary.equiv (decode a bit x)).val := by
  simp only [bitRank,decode,Fin.val_inj]
  split <;> first | rfl | split <;> rfl

private theorem computable_bitRank {z o : ℕ → ℕ} (hz : Computable z) (ho : Computable o) :
    Computable₂ fun j n => bitRank (z j) (o j) n := by
  have h : Primrec fun p : ℕ × ℕ × ℕ => bitRank p.1 p.2.1 p.2.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) Primrec.fst) (Primrec.const 1)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.const 2) (Primrec.const 0))
  exact h.to_comp.comp ((hz.comp Computable.fst).pair ((ho.comp Computable.fst).pair Computable.snd))

/-- Effective transition rows of the public candidate before ROM installation. -/
theorem effective_rows {A Q : ℕ → Type} {I : Type} [DecidableEq I]
    (a : ∀ j, CNumbering (A j)) (q : ∀ j, CNumbering (Q j)) (i : CNumbering I)
    (bit : ∀ j, Bool → A j) (sep blank : ∀ j, A j) (inp out : I)
    (m : ∀ j, Rule (A j) (Q j) I) (entry : ∀ j, Q j)
    (ha : Computable fun j => (a j).size) (hq : Computable fun j => (q j).size)
    (hf : Computable fun j => ((a j).equiv (bit j false)).val)
    (ht : Computable fun j => ((a j).equiv (bit j true)).val)
    (hs : Computable fun j => ((a j).equiv (sep j)).val)
    (hb : Computable fun j => ((a j).equiv (blank j)).val)
    (he : Computable fun j => ((q j).equiv (entry j)).val)
    (rows : Routing.Rows) (hr : Computable₂ rows)
    (correct : ∀ j z r, rows j (((q j).equiv z).val,((i.arrow (a j)).equiv r).val) =
      (m j z r).map fun v => (((q j).equiv v.1).val,((i.arrow ((a j).prod CNumbering.move)).equiv v.2).val)) :
    let codec j := oneHot (a j).equiv (blank j)
    EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i.option)
      (fun j => CNumbering.pipeline (a j) (CNumbering.controller (a j) (q j) i (a j).size).align (a j).size)
      (fun j => Pipeline.sourceMachine (codec j) (bit j) (sep j) (decode (a j) (bit j))
        inp out (m j) (entry j)) := by
  let c j := oneHot (a j).equiv (blank j)
  let digit j := decode (a j) (bit j)
  let rank j := bitRank ((a j).equiv (bit j false)).val ((a j).equiv (bit j true)).val
  obtain ⟨ex,_,hx,hxc⟩ := ExpandRows.oneHot_family a bit sep blank ha hf ht hs hb
  obtain ⟨_,hc,hcc⟩ := CompactRows.compile_family a blank digit rank ha hb (computable_bitRank hf ht)
    (fun j x => bitRank_eq (a j) (bit j) x)
  let u j := CNumbering.controller (a j) (q j) i (a j).size
  have hctrl : Computable fun j => (u j).size := (Phase.states a q i (fun j => (a j).size) ha hq ha).size_eff
  have base : EffectiveRows CNumbering.ternary i u (fun j => CommonAlphabet.rule (c j) (m j)) :=
    ⟨Phase.packed a q i ha hq blank rows, Phase.computable_packed a q i ha hq blank hb rows hr,
      Phase.packed_correct a q i ha hq blank rows m correct⟩
  have core := (base.commonBlank CNumbering.publicLetter (fun _ => (none : Option Bool))).align
    out (none : Public.Letter) Public.sep (fun j => readStart (c j) (entry j)) hctrl
    (Phase.readStart_rank a q i ha hq c ha entry he)
  exact PipelineRows.effective_pipeline a (fun j => (u j).align) i.option c bit sep digit
    (some inp) (some out) _ (fun _ => .boot) ha (PipelineRows.computable_align_size u hctrl)
    ha (Computable.const 0) ⟨ex,hx,hxc⟩ core ⟨_,hc,hcc⟩

end Generator.PublicProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxComplete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered transition rows for the final stack output copy

The new output tape and the copying state both have index zero. All previous
heads and runnable states shift by one. A blank at the designated source head
ends copying.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompleteRows

open IntegerMultiplication CommonAlphabet CNumbering
open StackRows (option_none option_some)

variable {A Q I : Type}

private theorem pack_eq {G H : Type} (g : CNumbering G) (h : CNumbering H)
    (f : ℕ → ℕ) (v : G → H) (digits : ∀ x, f ((g.equiv x).val) = (h.equiv (v x)).val) :
    pack h.size g.size f = ((g.arrow h).equiv v).val := by
  rw [← encodeBase_arrow]
  unfold pack
  have range : (List.finRange g.size).map Fin.val = List.range g.size := by
    apply List.ext_getElem <;> simp
  rw [← range, CNumbering.all, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact (by simpa using digits (g.equiv.symm k))

private theorem cmdRank (a : CNumbering A) (v : Option A) (m : TM.Move) :
    ((a.option.prod CNumbering.move).equiv (v,m)).val =
      (CNumbering.move.equiv m).val+3*(a.option.equiv v).val := rfl

private theorem read_eq (a : CNumbering A) (i : CNumbering I) (top : Option I → Option A) :
    oldReads a.option.size i.size ((i.option.arrow a.option).equiv top).val =
      ((i.arrow a.option).equiv (fun x => top (some x))).val :=
  pack_eq i a.option _ _ fun x => (by
    simpa only [option_some] using digit_arrow i.option a.option top (some x))

open _root_.OAI.Computability.IntegerMultiplication.SM (preserve)
open _root_.OAI.Computability.IntegerMultiplication.SM (right)

/-- The numeric output adapter preserves the lifted machine's ordinary rows and
implements the physical source-to-output copy when it reaches the copying state. -/
theorem row_eq [DecidableEq I] (a : CNumbering A) (q : CNumbering Q) (i : CNumbering I)
    (k : I) (m : TM.Rule (Option A) Q I) (orig : ℕ × ℕ → Option (ℕ × ℕ))
    (source : ∀ s top, orig ((q.equiv s).val, ((i.arrow a.option).equiv top).val) =
      (m s top).map fun z => ((q.equiv z.1).val, ((i.arrow (a.option.prod CNumbering.move)).equiv z.2).val))
    (s : Option Q) (top : Option I → Option A) :
    row a.option.size i.size (i.equiv k).val orig
      ((q.option.equiv s).val, ((i.option.arrow a.option).equiv top).val) =
      (SM.withOutput k m s top).map fun z => ((q.option.equiv z.1).val,
        ((i.option.arrow (a.option.prod CNumbering.move)).equiv z.2).val) := by
  let R := ((i.option.arrow a.option).equiv top).val
  let b := a.option.size
  let rank := (i.equiv k).val
  have read (j : Option I) : digit b R (i.option.equiv j).val = (a.option.equiv (top j)).val :=
    digit_arrow i.option a.option top j
  have sourceRead : digit b R (rank+1) = (a.option.equiv (top (some k))).val := by
    simpa only [option_some, rank] using read (some k)
  have preserveRank (j : Option I) :
      keep b R (i.option.equiv j).val = ((a.option.prod CNumbering.move).equiv (preserve (top j))).val := by
    rw [keep, read, preserve, cmdRank]
    rfl
  change row b i.size rank orig ((q.option.equiv s).val, R) = _
  cases s with
  | some s =>
    simp only [row, option_some, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, SM.withOutput]
    rw [read_eq a i top, source]
    cases hm : m s (fun x => top (some x)) with
    | none =>
      simp only [Option.map_none, Option.elim_none, Option.map_some, option_none]
      exact congrArg (fun v => some (0,v))
        (pack_eq i.option (a.option.prod CNumbering.move) _ _ preserveRank)
    | some z =>
      obtain ⟨s',o⟩ := z
      simp only [Option.map_some, Option.elim_some, option_some, Option.some.injEq, Prod.mk.injEq, true_and]
      apply pack_eq i.option (a.option.prod CNumbering.move)
      intro j
      cases j with
      | none => simpa only [oldCmd, option_none, ↓reduceIte] using preserveRank none
      | some j =>
        have base : (a.option.prod CNumbering.move).size = b*3 := rfl
        simpa only [oldCmd, option_some, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, base]
          using digit_arrow i (a.option.prod CNumbering.move) o j
  | none =>
    simp only [row, option_none, ↓reduceIte, SM.withOutput, sourceRead]
    cases hk : top (some k) with
    | none => simp only [option_none, ↓reduceIte, Option.map_none]
    | some v =>
      simp only [option_some, Nat.succ_ne_zero, ↓reduceIte, Option.map_some, option_none,
        Option.some.injEq, Prod.mk.injEq, true_and]
      apply pack_eq i.option (a.option.prod CNumbering.move)
      intro j
      cases j with
      | none =>
        rw [option_none, copyCmd, ite_eq_left rfl, sourceRead, hk, right, cmdRank]
        rfl
      | some j =>
        rw [option_some, copyCmd, ite_eq_right (Nat.succ_ne_zero _)]
        by_cases h : j = k
        · subst j
          simp only [rank, ↓reduceIte, right, cmdRank, option_none, Nat.mul_zero, Nat.add_zero]
          rfl
        · have ne : (i.equiv j).val + 1 ≠ rank + 1 :=
            fun e => h (i.equiv.injective (Fin.ext (Nat.succ.inj e)))
          rw [ite_eq_right ne]
          simpa only [option_some, ite_eq_right h] using preserveRank (some j)

end Generator.CompleteRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxCompleteEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families of physical stack machines with an output copy -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompleteRows

open IntegerMultiplication CommonAlphabet CNumbering

variable {X : Type*} [Primcodable X]

private theorem primrec_pack {b n : X → ℕ} {f : X → ℕ → ℕ}
    (hb : Primrec b) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => pack (b x) (n x) (f x) :=
  primrec_encodeBase.comp hb (Primrec.list_map (Primrec.list_range.comp hn) hf)

private theorem primrec_oldReads {b n r : X → ℕ} (hb : Primrec b) (hn : Primrec n) (hr : Primrec r) :
    Primrec fun x => oldReads (b x) (n x) (r x) :=
  primrec_pack hb hn (primrec_digit (hb.comp Primrec.fst) (hr.comp Primrec.fst)
    (Primrec.succ.comp Primrec.snd)).to₂

private theorem primrec_keep {b r j : X → ℕ} (hb : Primrec b) (hr : Primrec r) (hj : Primrec j) :
    Primrec fun x => keep (b x) (r x) (j x) :=
  Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 3) (primrec_digit hb hr hj))

private theorem primrec_oldCmd {b r acts j : X → ℕ} (hb : Primrec b) (hr : Primrec r)
    (ha : Primrec acts) (hj : Primrec j) : Primrec fun x => oldCmd (b x) (r x) (acts x) (j x) :=
  Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) (primrec_keep hb hr hj)
    (primrec_digit (Primrec.nat_mul.comp hb (Primrec.const 3)) ha (Primrec.nat_sub.comp hj (Primrec.const 1)))

private theorem primrec_copyCmd {b k r j : X → ℕ} (hb : Primrec b) (hk : Primrec k)
    (hr : Primrec r) (hj : Primrec j) : Primrec fun x => copyCmd (b x) (k x) (r x) (j x) :=
  Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
    (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 3)
      (primrec_digit hb hr (Primrec.succ.comp hk))))
    (Primrec.ite (Primrec.eq.comp hj (Primrec.succ.comp hk)) (Primrec.const 2) (primrec_keep hb hr hj))

private theorem primrec_finish {b n k q r : X → ℕ} {o : X → Option (ℕ × ℕ)}
    (hb : Primrec b) (hn : Primrec n) (hk : Primrec k) (hq : Primrec q)
    (hr : Primrec r) (ho : Primrec o) :
    Primrec fun x => finish (b x) (n x) (k x) (q x) (r x) (o x) := by
  have base := Primrec.nat_mul.comp hb (Primrec.const 3)
  have count := Primrec.succ.comp hn
  apply Primrec.ite (Primrec.eq.comp hq (Primrec.const 0))
  · exact Primrec.ite (Primrec.eq.comp (primrec_digit hb hr (Primrec.succ.comp hk)) (Primrec.const 0))
      (Primrec.const none) (Primrec.option_some.comp ((Primrec.const 0).pair
        (primrec_pack base count
          (primrec_copyCmd (hb.comp Primrec.fst) (hk.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd).to₂)))
  · apply (Primrec.option_casesOn ho _ _).of_eq
    · intro x
      cases o x <;> rfl
    · exact Primrec.option_some.comp ((Primrec.const 0).pair (primrec_pack base count
        (primrec_keep (hb.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd).to₂))
    · exact (Primrec.option_some.comp ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (primrec_pack (base.comp Primrec.fst) (count.comp Primrec.fst)
          (primrec_oldCmd (hb.comp (Primrec.fst.comp Primrec.fst)) (hr.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂))).to₂

private theorem finishFrame : Primrec (fun p : Frame =>
    finish p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  primrec_finish Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

set_option maxHeartbeats 500000 in
/-- Vary the alphabet, stack count, designated register, and original row function together. -/
theorem computable_row {b n k : ℕ → ℕ} {orig : ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hb : Computable b) (hn : Computable n) (hk : Computable k) (ho : Computable₂ orig) :
    Computable₂ fun j p => row (b j) (n j) (k j) (orig j) p := by
  let X := ℕ × (ℕ × ℕ)
  have t : Computable (fun p : X => p.2.2) := Computable.snd.comp Computable.snd
  have s : Computable (fun p : X => p.2.1) := Computable.fst.comp Computable.snd
  have hreads : Computable fun p : X => oldReads (b p.1) (n p.1) p.2.2 :=
    (primrec_oldReads Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp.comp
      ((hb.comp Computable.fst).pair ((hn.comp Computable.fst).pair t))
  let prev (p : X) := orig p.1 (p.2.1-1,oldReads (b p.1) (n p.1) p.2.2)
  have old : Computable prev :=
    ho.comp Computable.fst ((Primrec.nat_sub.to_comp.comp s (Computable.const 1)).pair hreads)
  let bundle (p : X) : Frame := (b p.1,n p.1,k p.1,p.2.1,p.2.2,prev p)
  have packed : Computable bundle := (hb.comp Computable.fst).pair ((hn.comp Computable.fst).pair
    ((hk.comp Computable.fst).pair (s.pair (t.pair old))))
  change Computable (fun p : X => row (b p.1) (n p.1) (k p.1) (orig p.1) p.2)
  apply (finishFrame.to_comp.comp packed).of_eq
  intro p
  rfl

/-- The compiled machine includes the new, initially separate output tape. All three
finite sizes and every row of the physical rule are computable in the family index. -/
theorem compile_family {A Q I : ℕ → Type} [∀ j, DecidableEq (I j)]
    (a : ∀ j, CNumbering (A j)) (q : ∀ j, CNumbering (Q j)) (i : ∀ j, CNumbering (I j))
    (k : ∀ j, I j) (m : ∀ j, SM.Rule (A j) (Q j) (I j))
    (orig : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (ha : Computable fun j => (a j).size) (hq : Computable fun j => (q j).size)
    (hi : Computable fun j => (i j).size) (hk : Computable fun j => ((i j).equiv (k j)).val)
    (ho : Computable₂ orig) (hs : ∀ j, StackRows.Sources (a j) (q j) (i j) (m j) (orig j)) :
    let state := fun j => (StackRows.pc (a j) (q j) (i j)).option
    let letter := fun j => (a j).option
    let heads := fun j => (i j).option
    let rows j := row (letter j).size (i j).size ((i j).equiv (k j)).val
      (StackRows.row (a j).size (q j).size (i j).size (orig j))
    Computable (fun j => (state j).size) ∧ Computable (fun j => (letter j).size) ∧
    Computable (fun j => (heads j).size) ∧ Computable₂ rows ∧ ∀ j s top,
      rows j (((state j).equiv s).val,(((heads j).arrow (letter j)).equiv top).val) =
        ((SM.complete (k j) (m j)) s top).map fun z => (((state j).equiv z.1).val,
          (((heads j).arrow ((letter j).prod CNumbering.move)).equiv z.2).val) := by
  obtain ⟨state,letter,rows,valid⟩ := StackRows.compile_family a q i m orig ha hq hi ho hs
  exact ⟨Primrec.succ.to_comp.comp state, letter, Primrec.succ.to_comp.comp hi,
    computable_row letter hi hk rows, fun j => row_eq (a j) (StackRows.pc (a j) (q j) (i j))
      (i j) (k j) (SM.toTM (m j)) _ (valid j)⟩

end Generator.CompleteRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses of compiler locations in a finite list

Different occurrences of the same compiler location denote one state. An injective
encoding of locations gives a numbering by positions in the deduplicated list of
codes. Both lookup directions depend primitively recursively on that list.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SyntaxAddress

open CommonAlphabet

variable {T N : Type} [DecidableEq N]

theorem rank_lt_iff {codes : List N} {n : N} : rank codes n < size codes ↔ n ∈ codes := by
  simp [rank, size, List.idxOf_lt_length_iff]

theorem numbering_read (encode : T ↪ N) (l : List T) (i : Fin (numbering encode l).size) :
    read (l.map encode) i.val = some (encode (((numbering encode l).equiv.symm i).val)) := by
  obtain ⟨x, rfl⟩ := (numbering encode l).equiv.surjective i
  simp only [Equiv.symm_apply_apply, numbering_rank, read, rank]
  rw [List.getElem?_eq_getElem, List.getElem_idxOf]
  exact (rank_lt_iff.mpr (List.mem_map.mpr ⟨x.val, x.property, rfl⟩))

variable [Primcodable N]

theorem primrec_dedup : Primrec (List.dedup : List N → List N) := by
  let step (p : N × List N) := if p.2.idxOf p.1 < p.2.length then p.2 else p.1 :: p.2
  have hs : Primrec step := Primrec.ite
    (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)) Primrec.snd Primrec.list_cons
  have h := Primrec.list_foldr (α := List N) Primrec.id (Primrec.const ([] : List N))
    (hs.comp Primrec.snd).to₂
  apply h.of_eq
  intro l
  change l.foldr (fun b s => step (b, s)) [] = l.dedup
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ih, List.dedup_cons']
    simp only [step, List.idxOf_lt_length_iff]

theorem primrec_size : Primrec (size (N := N)) := Primrec.list_length.comp primrec_dedup

theorem primrec_rank : Primrec₂ (rank (N := N)) :=
  (Primrec.list_idxOf.comp Primrec.snd (primrec_dedup.comp Primrec.fst)).to₂

theorem primrec_read : Primrec₂ (read (N := N)) :=
  (Primrec.list_getElem?.comp (primrec_dedup.comp Primrec.fst) Primrec.snd).to₂

end Generator.SyntaxAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxNumbering
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Program-dependent pointer and register numbers for the P192 compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

theorem primrec_touchedKey : Primrec touchedKey := by
  have fields : Primrec (fun k : ℕ => (Encodable.decode (α := List ℕ) k).getD []) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have tag := (Primrec.list_getD 0).comp fields (Primrec.const 0)
  exact Primrec.ite ((Primrec.nat_le.comp (Primrec.const 1) tag).and
    (Primrec.nat_le.comp tag (Primrec.const 3)))
    ((Primrec.list_getD 0).comp fields (Primrec.const 1)) (Primrec.const 0)

theorem touchedKey_key (p : Prog A) : touchedKey (key letter p) = Prog.touched p := by
  cases p <;> simp [key, touchedKey, Prog.touched]

theorem primrec_registerNames : Primrec registerNames :=
  Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_map Primrec.id (primrec_touchedKey.comp (Primrec.snd.comp Primrec.snd)).to₂)

theorem registerNames_sites (U : List (Prog.Loc A)) :
    registerNames (U.map (site letter)) = Prog.used U := by
  simp [registerNames, Prog.used, site, Function.comp_def, touchedKey_key]

theorem ptr_read (U : List (Prog.Loc A)) (i : Fin (ptrNumbering letter U).size) :
    read (U.map (site letter)) i.val =
      some (site letter (((ptrNumbering letter U).equiv.symm i).val)) :=
  numbering_read ⟨site letter, site_injective letter⟩ U i

namespace Effective

variable {X : Type} [Primcodable X] {p : X → Prog A} {letter}

theorem ptrSize (hp : Effective letter p) :
    Computable fun x => (ptrNumbering letter (Prog.sites [] (p x))).size :=
  primrec_size.to_comp.comp (Computable.snd.comp hp)

theorem used (hp : Effective letter p) : Computable fun x => Prog.used (Prog.sites [] (p x)) :=
  (primrec_registerNames.to_comp.comp (Computable.snd.comp hp)).of_eq
    (fun _ => registerNames_sites letter _)

theorem idxSize (hp : Effective letter p) :
    Computable fun x => (idxNumbering (Prog.sites [] (p x))).size :=
  (primrec_size.to_comp.comp hp.used).of_eq (fun _ => (idx_size _).symm)

end Effective
end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxTransition
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical transitions of the structured-program compiler

A row stores the next site and at most one stack change. Stack zero carries
return addresses, and stack `i+1` is the source program's register `i`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Transition

open IntegerMultiplication

variable {A : Type} [Fintype A] (letter : A ↪ ℕ) (U : List (Prog.Loc A))

omit [Fintype A] in
theorem register_injective : Function.Injective (register U) := by
  rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h <;> simp_all [register]

private theorem row_go (q : Prog.Pc U) (j : Prog.Ix U) :
    rowAt (go (pcKey letter U q)) (register U j) =
      nativeAt letter U (some (q, fun _ => .skip)) j := rfl

private theorem row_act (q : Prog.Pc U) (i j : Prog.Ix U) (a : SM.Action (Prog.Sym U))
    (v : Option Symbol) (e : actionKey letter U a = some v) :
    rowAt (act (register U i) v (pcKey letter U q)) (register U j) =
      nativeAt letter U (some (q, Function.update (fun _ => .skip) i a)) j := by
  classical
  by_cases h : j = i
  · subst j
    simp [rowAt, act, nativeAt, e]
  · have ne := (register_injective U).ne (Ne.symm h)
    simp [rowAt, act, nativeAt, Function.update_of_ne h, ne, actionKey]

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)
open _root_.OAI.Computability.IntegerMultiplication.Prog (touched_mem)

private theorem resolve_pc (Γ : Scope A) (c : Prog A) :
    resolve (U.map (site letter)) (Γ.map (key letter),key letter c) =
      pcKey letter U (pc U Γ c) := by
  classical
  change resolve _ (site letter (Γ,c)) = _
  have mem : site letter (Γ,c) ∈ U.map (site letter) ↔ (Γ,c) ∈ U := by
    simp [(site_injective letter).eq_iff]
  unfold resolve
  rw [if_congr (List.idxOf_lt_length_iff.trans mem) rfl rfl]
  by_cases h : (Γ,c) ∈ U <;> simp [pc, pcKey, h]

private theorem lookup_option (v : Option A) (f : Option A → Prog A) :
    (Prog.options.map (fun a => key letter (f a))).getD
      ((options letter).idxOf (v.map letter)) 0 = key letter (f v) := by
  classical
  have inj : Function.Injective (Option.map (⇑letter)) := Option.map_injective letter.injective
  have hm : v.map letter ∈ options letter := List.mem_map.mpr ⟨v,Prog.mem_options v,rfl⟩
  have lt := List.idxOf_lt_length_of_mem hm
  have hs : (options letter).length = (Prog.options (A := A)).length := by simp [options]
  have hj : (options letter).idxOf (v.map letter) < (Prog.options (A := A)).length := by omega
  have he := List.getElem_idxOf lt
  simp only [options, List.getElem_map] at he
  have hpoint := inj he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [List.length_map] using hj)]
  simp only [Option.getD_some, List.getElem_map, options, hpoint]

/-- Expanding the numerical row at any physical stack gives exactly the
transition the P192 compiler specifies for that stack, for every read tuple. -/
theorem step_correct (q : Prog.Pc U) (stk : Prog.Ix U → Option (Prog.Sym U)) (heads : Heads)
    (reads : ∀ k, readHead heads (register U k) = (stk k).map (symbolKey letter U))
    (j : Prog.Ix U) :
    rowAt (step (options letter) (U.map (site letter)) heads (pcKey letter U q)) (register U j) =
      nativeAt letter U (Prog.compile U q stk) j := by
  classical
  cases q with
  | none =>
    change rowAt (ret heads) _ = _
    unfold ret
    rw [show readHead heads 0 = _ from reads none]
    cases h : stk none with
    | none => simp [Prog.compile, h, rowAt, nativeAt]
    | some a =>
      cases a with
      | inl v => simp [symbolKey, Prog.compile, h, rowAt, nativeAt]
      | inr p =>
        simpa only [symbolKey, Option.map_some, Sum.map_inr, Sum.getRight?_inr, Option.bind_some,
          Prog.compile, h, pcKey, register, Option.elim_none] using row_act letter U (some p) none j .pop none rfl
  | some p =>
    obtain ⟨⟨Γ,c⟩, mem⟩ := p
    change rowAt (instruction _ _ _ (Γ.map (key letter)) (fields (key letter c))) _ = _
    cases c with
    | pass =>
      simpa [key, fields, instruction, Prog.compile, pcKey] using row_go letter U none j
    | push i a =>
      have hi := Prog.ix_val U i (touched_mem U Γ (.push i a) mem)
      simpa [key, fields, instruction, Prog.compile, register, pcKey, hi] using
        row_act letter U none (some (ix U i)) j (.push (.inl a)) (some (.inl (letter a))) rfl
    | pop i =>
      have hi := Prog.ix_val U i (touched_mem U Γ (.pop i) mem)
      simpa [key, fields, instruction, Prog.compile, register, pcKey, hi] using
        row_act letter U none (some (ix U i)) j .pop none rfl
    | look i f =>
      have hi := Prog.ix_val U i (touched_mem U Γ (.look i f) mem)
      have hr := reads (some (ix U i))
      simp only [register, Option.elim_some, hi] at hr
      cases hv : stk (some (ix U i)) with
      | none =>
        have hb := lookup_option letter none f
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_none] at hb
        simpa [key, fields, instruction, look, Prog.compile, hr, hv, hb, resolve_pc] using
          row_go letter U (pc U Γ (f none)) j
      | some v =>
        cases v with
        | inl v =>
          have hb := lookup_option letter (some v) f
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some] at hb
          simpa [key, fields, instruction, look, Prog.compile, hr, hv, symbolKey, hb, resolve_pc] using
            row_go letter U (pc U Γ (f (some v))) j
        | inr p =>
          simp [key, fields, instruction, look, Prog.compile, hr, hv, symbolKey, nativeAt, rowAt]
    | join a b =>
      cases hp : pc U Γ b with
      | none => simp [key, fields, instruction, Prog.compile, resolve_pc, hp, pcKey, nativeAt, rowAt]
      | some p =>
        simpa [key, fields, instruction, Prog.compile, resolve_pc, hp, pcKey, register] using
          row_act letter U (pc U Γ a) none j (.push (.inr p)) (some (.inr (site letter p.val))) rfl
    | tie a =>
      have dest := resolve_pc letter U (a::Γ) a
      rw [List.map_cons] at dest
      simpa [key, fields, instruction, Prog.compile, dest] using row_go letter U (pc U (a::Γ) a) j
    | again i =>
      cases hp : Γ[i]? with
      | none => simp [key, fields, instruction, Prog.compile, hp, nativeAt, rowAt]
      | some a =>
        have dest := resolve_pc letter U (Γ.drop i) a
        rw [List.map_drop] at dest
        simpa [key, fields, instruction, Prog.compile, hp, dest] using row_go letter U (pc U (Γ.drop i) a) j

end GeneratorSyntax.Transition

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a packed compiler row into its named-stack input -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress Transition

variable {A : Type} [Fintype A]

variable (a : CNumbering A) (U : List (Prog.Loc A))

theorem decodePC_eq (q : Prog.Pc U) :
    decodePC (U.map (site (letter a))) ((pcs a U).equiv q).val = pcKey (letter a) U q := by
  cases q with
  | none =>
    change decodePC _ ((ptrNumbering (letter a) U).option.equiv none).val = none
    rw [Generator.StackRows.option_none]
    rfl
  | some p =>
    change decodePC _ ((ptrNumbering (letter a) U).option.equiv (some p)).val = some _
    rw [Generator.StackRows.option_some]
    simp only [decodePC, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (ptr_read (letter a) U ((ptrNumbering (letter a) U).equiv p)).trans
      (by rw [Equiv.symm_apply_apply])

theorem decodeTop_eq (v : Option (Prog.Sym U)) :
    decodeTop a.size (U.map (site (letter a))) ((symbols a U).option.equiv v).val =
      v.map (symbolKey (letter a) U) := by
  cases v with
  | none => simp [decodeTop]
  | some v =>
    simp only [Generator.StackRows.option_some, decodeTop, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Option.map_some]
    cases v with
    | inl x =>
      have h : ((symbols a U).equiv (.inl x)).val = (a.equiv x).val := rfl
      rw [h, ite_eq_left (a.equiv x).isLt]
      rfl
    | inr p =>
      have h : ((symbols a U).equiv (.inr p)).val = a.size + ((ptrNumbering (letter a) U).equiv p).val := rfl
      rw [h, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [ptr_read (letter a) U ((ptrNumbering (letter a) U).equiv p), Equiv.symm_apply_apply]
      rfl

omit [Fintype A] in
theorem slot_eq (j : Prog.Ix U) :
    slot (Prog.used U) (register U j) = ((Pack.stacks U).equiv j).val := by
  cases j with
  | none => exact (Generator.StackRows.option_none (idxNumbering U)).symm
  | some i =>
    change rank (Prog.used U) i.val + 1 = ((idxNumbering U).option.equiv (some i)).val
    rw [Generator.StackRows.option_some, idx_rank]

omit [Fintype A] in
private theorem register_lt (j : Prog.Ix U) :
    register U j < (Prog.used U).foldr max 0 + 2 := by
  cases j with
  | none => simp [register]
  | some i =>
    have hi : i.val ≤ (Prog.used U).foldr max 0 := List.le_max_of_le i.property le_rfl
    change i.val + 1 < _ + 2
    omega

/-- The unpacked finite list gives the correct read symbol at every actual stack,
including registers whose names are widely separated. -/
theorem heads_eq (top : Prog.Ix U → Option (Prog.Sym U)) (j : Prog.Ix U) :
    readHead (heads a.size (U.map (site (letter a)))
      (((Pack.stacks U).arrow (symbols a U).option).equiv top).val) (register U j) =
      (top j).map (symbolKey (letter a) U) := by
  simp only [readHead, heads, registerNames_sites, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (register_lt U j), Option.map_some, Option.getD_some, slot_eq]
  have digit := CNumbering.digit_arrow (Pack.stacks U) (symbols a U).option top j
  exact (congrArg (decodeTop a.size (U.map (site (letter a)))) digit).trans (decodeTop_eq a U (top j))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed destinations and action tuples for the structured stack compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress Generator.StackRows Transition


variable {A : Type} [Fintype A] (a : CNumbering A) (U : List (Prog.Loc A))

private theorem stateDigit_eq (q : Prog.Pc U) :
    stateDigit (U.map (site (letter a))) (pcKey (letter a) U q) = ((pcs a U).equiv q).val := by
  cases q with
  | none => exact (option_none _).symm
  | some p => exact (option_some (ptrNumbering (letter a) U) p).symm

private theorem symbolDigit_eq (s : Prog.Sym U) :
    symbolDigit a.size (U.map (site (letter a))) (symbolKey (letter a) U s) =
      ((symbols a U).equiv s).val := by
  cases s with
  | inl x => rfl
  | inr p => rfl

private theorem actionDigit_eq (op : SM.Action (Prog.Sym U)) :
    actionDigit a.size (U.map (site (letter a))) (actionKey (letter a) U op) =
      ((action (symbols a U)).equiv op).val := by
  cases op <;> simp [actionKey, actionDigit, symbolDigit_eq]

private theorem stack_index (k : Prog.Ix U) :
    (stackNames (U.map (site (letter a))))[((Pack.stacks U).equiv k).val]? = some (register U k) := by
  cases k with
  | none =>
    rw [show ((Pack.stacks U).equiv none).val = 0 from option_none (idxNumbering U)]
    rfl
  | some k =>
    have h : ((Pack.stacks U).equiv (some k)).val = rank (Prog.used U) k.val + 1 :=
      (option_some (idxNumbering U) k).trans (congrArg Nat.succ (idx_rank U k))
    rw [h]
    simp only [stackNames, registerNames_sites, List.getElem?_cons_succ, List.getElem?_map,
      register, Option.elim_some]
    unfold rank
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr k.property))]
    simp

private theorem stackNames_eq :
    stackNames (U.map (site (letter a))) = (Pack.stacks U).all.map (register U) := by
  have len : (stackNames (U.map (site (letter a)))).length = (Pack.stacks U).size := by
    simp [Pack.stacks, CNumbering.option, idx_size, stackNames, registerNames_sites, size]
  apply List.ext_getElem
  · simpa only [List.length_map, CNumbering.all, List.length_finRange] using len
  · intro i hi hj
    let j : Fin (Pack.stacks U).size := ⟨i,len ▸ hi⟩
    have h := stack_index a U ((Pack.stacks U).equiv.symm j)
    rw [Equiv.apply_symm_apply] at h
    change (stackNames (U.map (site (letter a))))[i]? = _ at h
    rw [List.getElem?_eq_getElem hi] at h
    simpa [CNumbering.all, j] using Option.some.inj h

/-- Pointwise agreement with the stack compiler determines its entire packed row,
including the halt case and all unchanged registers. -/
theorem output_correct (raw : Result)
    (actual : Option (Prog.Pc U × (Prog.Ix U → SM.Action (Prog.Sym U))))
    (rows : ∀ j, rowAt raw (register U j) = nativeAt (letter a) U actual j) :
    output a.size (U.map (site (letter a))) raw = actual.map fun z =>
      (((pcs a U).equiv z.1).val, (((Pack.stacks U).arrow (action (symbols a U))).equiv z.2).val) := by
  cases raw with
  | none => cases actual <;> have h := rows none <;> simp_all [output, rowAt, nativeAt]
  | some v =>
    obtain ⟨q,change⟩ := v
    cases actual with
    | none => simpa [rowAt, nativeAt] using rows none
    | some z =>
      obtain ⟨next,ops⟩ := z
      have eqs (j : Prog.Ix U) : q = pcKey (letter a) U next ∧
          changeAt change (register U j) = actionKey (letter a) U (ops j) := by
        simpa only [rowAt, nativeAt, Option.map_some, Option.some.injEq, Prod.mk.injEq, changeAt]
          using rows j
      rw [(eqs none).1]
      simp only [output, Option.map_some, Option.some.injEq, Prod.mk.injEq, stateDigit_eq, true_and]
      rw [← CNumbering.encodeBase_arrow]
      change CNumbering.encodeBase _ _ = CNumbering.encodeBase (a.size + size _ + 2) _
      congr 1
      rw [stackNames_eq, List.map_map]
      apply List.map_congr_left
      intro j _
      exact (congrArg (actionDigit a.size _) (eqs j).2).trans (actionDigit_eq a U (ops j))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed numerical transition rows for the structured-program compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet Transition

/-- All complete and partial source units have the same numerical row semantics
as the P192 compiler, including returns, absent targets and unchanged stacks. -/
theorem sources {A : Type} [Fintype A] (a : CNumbering A) (U : List (Prog.Loc A)) :
    Generator.StackRows.Sources (symbols a U) (pcs a U) (Pack.stacks U) (Prog.compile U)
      (sourceRow a.size (options (letter a)) (U.map (site (letter a)))) := by
  intro q top
  unfold sourceRow
  rw [decodePC_eq]
  apply output_correct
  intro j
  apply step_correct
  exact heads_eq a U top

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackInputEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective decoding of packed stack readings -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open CommonAlphabet Generator.SyntaxAddress

variable {X : Type} [Primcodable X]

theorem primrec_decodePC : Primrec₂ decodePC := by
  apply Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const none)
  exact primrec_read.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

theorem primrec_decodeTop {aSize : X → ℕ} {sites : X → List Site} {n : X → ℕ}
    (ha : Primrec aSize) (hs : Primrec sites) (hn : Primrec n) :
    Primrec fun x => decodeTop (aSize x) (sites x) (n x) := by
  let j (x : X) := n x - 1
  have hj : Primrec j := Primrec.nat_sub.comp hn (Primrec.const 1)
  apply Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const none)
  apply Primrec.ite (Primrec.nat_lt.comp hj ha) (Primrec.option_some.comp (Primrec.sumInl.comp hj))
  exact Primrec.option_map (primrec_read.comp hs (Primrec.nat_sub.comp hj ha))
    (Primrec.sumInr.comp Primrec.snd).to₂

theorem primrec_slot : Primrec₂ slot := by
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (primrec_rank.comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))

theorem primrec_heads {aSize : X → ℕ} {sites : X → List Site} {packed : X → ℕ}
    (ha : Primrec aSize) (hs : Primrec sites) (hr : Primrec packed) :
    Primrec fun x => heads (aSize x) (sites x) (packed x) := by
  have names := primrec_registerNames.comp hs
  have maxName := Primrec.list_foldr names (Primrec.const 0) (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have base := Primrec.succ.comp (Primrec.nat_add.comp ha (primrec_size.comp hs))
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp maxName (Primrec.const 2)))
  exact (primrec_decodeTop (ha.comp Primrec.fst) (hs.comp Primrec.fst)
    (CNumbering.primrec_digit (base.comp Primrec.fst) (hr.comp Primrec.fst)
      (primrec_slot.comp (names.comp Primrec.fst) Primrec.snd))).to₂

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackOutputEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive packing of sparse compiler output -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open Transition Generator.SyntaxAddress CommonAlphabet

variable {X : Type} [Primcodable X]

private theorem elimOption {B C : Type} [Primcodable B] [Primcodable C]
    {o : X → Option B} {f : X → C} {g : X → B → C} (ho : Primrec o)
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun x => (o x).elim (f x) (g x) :=
  (Primrec.option_casesOn ho hf hg).of_eq fun x => by cases o x <;> rfl

theorem primrec_stateDigit {sites : X → List Site} {q : X → Option Site}
    (hs : Primrec sites) (hq : Primrec q) : Primrec fun x => stateDigit (sites x) (q x) :=
  elimOption hq (Primrec.const 0) (Primrec.succ.comp
    (primrec_rank.comp (hs.comp Primrec.fst) Primrec.snd)).to₂

theorem primrec_symbolDigit {aSize : X → ℕ} {sites : X → List Site} {s : X → Symbol}
    (ha : Primrec aSize) (hs : Primrec sites) (hr : Primrec s) :
    Primrec fun x => symbolDigit (aSize x) (sites x) (s x) :=
  (Primrec.sumCasesOn hr Primrec₂.right
    (Primrec.nat_add.comp (ha.comp Primrec.fst) (primrec_rank.comp (hs.comp Primrec.fst) Primrec.snd)).to₂).of_eq
    fun x => by cases s x <;> rfl

theorem primrec_actionDigit {aSize : X → ℕ} {sites : X → List Site} {c : X → Option (Option Symbol)}
    (ha : Primrec aSize) (hs : Primrec sites) (hc : Primrec c) :
    Primrec fun x => actionDigit (aSize x) (sites x) (c x) :=
  elimOption hc (Primrec.const 0) (elimOption Primrec.snd (Primrec.const 1)
    (Primrec.nat_add.comp (primrec_symbolDigit (ha.comp (Primrec.fst.comp Primrec.fst))
      (hs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (Primrec.const 2)).to₂).to₂

theorem primrec_stackNames : Primrec stackNames :=
  Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_map
    (primrec_dedup.comp primrec_registerNames) (Primrec.succ.comp Primrec.snd).to₂)

theorem primrec_changeAt : Primrec₂ changeAt :=
  Primrec.option_bind Primrec.fst (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none)).to₂

theorem primrec_output {aSize : X → ℕ} {sites : X → List Site} {r : X → Result}
    (ha : Primrec aSize) (hs : Primrec sites) (hr : Primrec r) :
    Primrec fun x => output (aSize x) (sites x) (r x) := by
  apply Primrec.option_map hr
  apply Primrec.pair
  · exact primrec_stateDigit (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  · apply CNumbering.primrec_encodeBase.comp
    · exact Primrec.nat_add.comp (Primrec.nat_add.comp (ha.comp Primrec.fst)
        (primrec_size.comp (hs.comp Primrec.fst))) (Primrec.const 2)
    · exact Primrec.list_map (primrec_stackNames.comp (hs.comp Primrec.fst))
        (primrec_actionDigit (ha.comp (Primrec.fst.comp Primrec.fst)) (hs.comp (Primrec.fst.comp Primrec.fst))
          (primrec_changeAt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxTransitionEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursiveness of compiled stack transitions

The control row is computed from the finite list of encoded sites and the finite
tuple of symbols at the stack heads. The row can then be projected to any individual
register by its numerical name.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Transition

variable {X : Type*} [Primcodable X]

private theorem primrec_fields : Primrec fields :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem primrec_idx {B : Type*} [Primcodable B] [DecidableEq B] [BEq B] [LawfulBEq B] :
    Primrec₂ (fun (a : B) (l : List B) => l.idxOf a) := by
  apply Primrec.list_idxOf.of_eq
  intro a l
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = a <;> simp_all

private theorem primrec_resolve : Primrec₂ resolve :=
  (Primrec.ite
    (Primrec.nat_lt.comp (primrec_idx.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

private theorem primrec_go : Primrec go :=
  Primrec.option_some.comp (Primrec.id.pair (Primrec.const none))

private theorem primrec_act {i : X → ℕ} {a : X → Option Symbol} {q : X → Option Site}
    (hi : Primrec i) (ha : Primrec a) (hq : Primrec q) :
    Primrec fun x => act (i x) (a x) (q x) :=
  Primrec.option_some.comp (hq.pair (Primrec.option_some.comp (hi.pair ha)))

private theorem primrec_getLeft : Primrec (Sum.getLeft? : Symbol → Option ℕ) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.option_some.comp Primrec.snd).to₂
    (Primrec₂.const none)).of_eq (by rintro (a|s) <;> rfl)

private theorem primrec_getRight : Primrec (Sum.getRight? : Symbol → Option Site) :=
  (Primrec.sumCasesOn Primrec.id (Primrec₂.const none)
    (Primrec.option_some.comp Primrec.snd).to₂).of_eq (by rintro (a|s) <;> rfl)

private theorem primrec_ret : Primrec ret :=
  Primrec.option_bind
    ((Primrec.option_bind₁ primrec_getRight).comp
      ((Primrec.list_getD none).comp Primrec.id (Primrec.const 0)))
    (primrec_act (Primrec.const 0) (Primrec.const none)
      (Primrec.option_some.comp Primrec.snd)).to₂

private theorem primrec_elim {A B : Type*} [Primcodable A] [Primcodable B]
    {o : X → Option A} {z : X → B} {g : X → A → B}
    (ho : Primrec o) (hz : Primrec z) (hg : Primrec₂ g) :
    Primrec fun x => (o x).elim (z x) (g x) :=
  (Primrec.option_casesOn ho hz hg).of_eq (fun x => by cases o x <;> rfl)

private theorem primrec_select {options : X → List (Option ℕ)} {sites : X → List Site}
    {scope branches : X → List ℕ} {v : X → Option ℕ} (ho : Primrec options)
    (hs : Primrec sites) (hc : Primrec scope) (hb : Primrec branches) (hv : Primrec v) :
    Primrec fun x => go (resolve (sites x)
      (scope x, (branches x).getD ((options x).idxOf (v x)) 0)) :=
  primrec_go.comp (primrec_resolve.comp hs
    (hc.pair ((Primrec.list_getD 0).comp hb (primrec_idx.comp hv ho))))

private theorem primrec_look {options : X → List (Option ℕ)} {sites : X → List Site}
    {heads : X → Heads} {scope branches : X → List ℕ} {i : X → ℕ}
    (ho : Primrec options) (hs : Primrec sites) (hh : Primrec heads) (hc : Primrec scope)
    (hi : Primrec i) (hb : Primrec branches) :
    Primrec fun x => look (options x) (sites x) (heads x) (scope x) (i x) (branches x) :=
  primrec_elim ((Primrec.list_getD none).comp hh (Primrec.succ.comp hi))
    (primrec_select ho hs hc hb (Primrec.const none))
    (Primrec.option_bind (primrec_getLeft.comp Primrec.snd)
      (primrec_select (ho.comp (Primrec.fst.comp Primrec.fst))
        (hs.comp (Primrec.fst.comp Primrec.fst)) (hc.comp (Primrec.fst.comp Primrec.fst))
        (hb.comp (Primrec.fst.comp Primrec.fst)) (Primrec.option_some.comp Primrec.snd)).to₂).to₂

private theorem primrec_instruction {options : X → List (Option ℕ)} {sites : X → List Site}
    {heads : X → Heads} {scope args : X → List ℕ} (ho : Primrec options) (hs : Primrec sites)
    (hh : Primrec heads) (hc : Primrec scope) (ha : Primrec args) :
    Primrec fun x => instruction (options x) (sites x) (heads x) (scope x) (args x) := by
  have field (j : ℕ) := (Primrec.list_getD 0).comp ha (Primrec.const j)
  have test (j : ℕ) := Primrec.eq.comp (field 0) (Primrec.const j)
  exact Primrec.ite (test 0) (Primrec.const (go none)) <|
    Primrec.ite (test 1)
      (primrec_act (Primrec.succ.comp (field 1))
        (Primrec.option_some.comp (Primrec.sumInl.comp (field 2))) (Primrec.const none)) <|
    Primrec.ite (test 2)
      (primrec_act (Primrec.succ.comp (field 1)) (Primrec.const none) (Primrec.const none)) <|
    Primrec.ite (test 3)
      (primrec_look ho hs hh hc (field 1) (Primrec.list_drop.comp (Primrec.const 2) ha)) <|
    Primrec.ite (test 4)
      (Primrec.option_bind (primrec_resolve.comp hs (hc.pair (field 2)))
        (primrec_act (Primrec.const 0) (Primrec.option_some.comp (Primrec.sumInr.comp Primrec.snd))
          ((primrec_resolve.comp hs (hc.pair (field 1))).comp Primrec.fst)).to₂) <|
    Primrec.ite (test 5)
      (primrec_go.comp (primrec_resolve.comp hs ((Primrec.list_cons.comp (field 1) hc).pair (field 1)))) <|
    Primrec.ite (test 6)
      (Primrec.option_bind (Primrec.list_getElem?.comp hc (field 1))
        (primrec_go.comp (primrec_resolve.comp (hs.comp Primrec.fst)
          (((Primrec.list_drop.comp (field 1) hc).comp Primrec.fst).pair Primrec.snd))).to₂)
      (Primrec.const none)

/-- Compute the full stack-machine transition, including every kind of structured instruction. -/
theorem primrec_step {options : X → List (Option ℕ)} {sites : X → List Site}
    {heads : X → Heads} {q : X → Option Site} (ho : Primrec options) (hs : Primrec sites)
    (hh : Primrec heads) (hq : Primrec q) :
    Primrec fun x => step (options x) (sites x) (heads x) (q x) :=
  primrec_elim hq (primrec_ret.comp hh)
    (primrec_instruction (ho.comp Primrec.fst) (hs.comp Primrec.fst) (hh.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (primrec_fields.comp (Primrec.snd.comp Primrec.snd))).to₂

end GeneratorSyntax.Transition

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPackEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric transition tables for computably varying P192 programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Generator.StackRows

variable {X : Type} [Primcodable X]

theorem primrec_sourceRow {aSize : X → ℕ} {opts : X → List (Option ℕ)} {sites : X → List Site}
    {adr : X → ℕ × ℕ} (ha : Primrec aSize) (ho : Primrec opts) (hs : Primrec sites)
    (hi : Primrec adr) : Primrec fun x => sourceRow (aSize x) (opts x) (sites x) (adr x) :=
  primrec_output ha hs (Transition.primrec_step ho hs (primrec_heads ha hs (Primrec.snd.comp hi))
    (primrec_decodePC.comp hs (Primrec.fst.comp hi)))

variable {A : Type} [Fintype A] (a : CNumbering A)

/-- Uniform counts and packed rows for the native stack compilation of structured programs. -/
theorem source_family (p : X → Prog A) (hp : Effective (letter a) p) :
    let U := fun x => Prog.sites [] (p x)
    let orig := fun x => sourceRow a.size (Transition.options (letter a)) ((U x).map (site (letter a)))
    Computable (fun x => (symbols a (U x)).size) ∧ Computable (fun x => (pcs a (U x)).size) ∧
      Computable (fun x => (Pack.stacks (U x)).size) ∧ Computable₂ orig ∧
      ∀ x, Sources (symbols a (U x)) (pcs a (U x)) (Pack.stacks (U x)) (Prog.compile (U x)) (orig x) := by
  have numeric : Primrec₂ (fun l adr => sourceRow a.size (Transition.options (letter a)) l adr) :=
    primrec_sourceRow (Primrec.const _) (Primrec.const _) Primrec.fst Primrec.snd
  have sites : Computable fun x => ((Prog.sites [] (p x)).map (site (letter a))) :=
    Computable.snd.comp hp
  exact ⟨Primrec.nat_add.to_comp.comp (Computable.const a.size) hp.ptrSize,
    Computable.succ.comp hp.ptrSize, Computable.succ.comp hp.idxSize,
    numeric.to_comp.comp (sites.comp Computable.fst) Computable.snd, fun x => sources a (Prog.sites [] (p x))⟩

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed transition rows on a fixed register bank

The old tape order can omit unused register names. Compressing the fixed read
tuple into that order and expanding the command tuple in the opposite direction
retains every original transition. Each omitted head preserves its symbol.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Padding

open IntegerMultiplication CommonAlphabet

variable {X Q I J : Type}
variable (x : CNumbering X) (q : CNumbering Q) (i : CNumbering I) (j : CNumbering J) (e : I ↪ J)

private theorem coordinates_mem (v : J) :
    (j.equiv v).val ∈ coordinates i j e ↔ ∃ u, e u = v := by
  simp [coordinates, Fin.val_injective.eq_iff, (j.equiv.injective).eq_iff, i.mem_all]

private theorem coordinates_idx (u : I) :
    (coordinates i j e).idxOf (j.equiv (e u)).val = (i.equiv u).val := by
  let f (k : Fin i.size) := (j.equiv (e (i.equiv.symm k))).val
  have hf : Function.Injective f :=
    Fin.val_injective.comp (j.equiv.injective.comp (e.injective.comp i.equiv.symm.injective))
  have c : coordinates i j e = (List.finRange i.size).map f := by
    simp only [coordinates, CNumbering.all, List.map_map]; rfl
  rw [c]
  have eqn : (j.equiv (e u)).val = f (i.equiv u) := by simp [f]
  rw [eqn]
  have hd := (List.nodup_finRange i.size).map hf
  have hlt : (i.equiv u).val < ((List.finRange i.size).map f).length := by simp
  have h := hd.idxOf_getElem (i.equiv u).val hlt
  simpa using h

private theorem extract_eq (r : J → X) :
    extract x.size (coordinates i j e) ((j.arrow x).equiv r).val =
      ((i.arrow x).equiv (r ∘ e)).val := by
  rw [← CNumbering.encodeBase_arrow i x (r ∘ e)]
  unfold extract coordinates
  rw [List.map_map]
  apply congrArg (CNumbering.encodeBase _)
  apply List.map_congr_left
  intro u _
  exact CNumbering.digit_arrow j x r (e u)

private theorem one_eq (r : J → X) (op : I → X × TM.Move) (v : J) :
    one x.size (coordinates i j e) ((j.arrow x).equiv r).val
      ((i.arrow (x.prod CNumbering.move)).equiv op).val (j.equiv v).val =
        ((x.prod CNumbering.move).equiv (CommonTapes.extend e op (fun v => (r v,.stay)) v)).val := by
  by_cases h : ∃ u, e u = v
  · obtain ⟨u,rfl⟩ := h
    have hm := (coordinates_mem i j e (e u)).2 ⟨u,rfl⟩
    unfold one
    rw [ite_eq_left (List.idxOf_lt_length_of_mem hm), coordinates_idx, CommonTapes.extend_apply]
    exact CNumbering.digit_arrow i (x.prod CNumbering.move) op u
  · have hm := mt (coordinates_mem i j e v).1 h
    unfold one
    rw [ite_eq_right (mt List.idxOf_lt_length_iff.mp hm), CNumbering.digit_arrow, CommonTapes.extend_off _ _ _ _ h]
    rfl

private theorem expand_eq (r : J → X) (op : I → X × TM.Move) :
    expand x.size j.size (coordinates i j e) ((j.arrow x).equiv r).val
      ((i.arrow (x.prod CNumbering.move)).equiv op).val =
      ((j.arrow (x.prod CNumbering.move)).equiv
        (CommonTapes.extend e op (fun v => (r v, .stay)))).val := by
  rw [← CNumbering.encodeBase_arrow j (x.prod CNumbering.move) (CommonTapes.extend e op (fun v => (r v,.stay)))]
  unfold expand
  rw [← List.map_coe_finRange_eq_range (n := j.size), CNumbering.all, List.map_map, List.map_map]
  apply congrArg (CNumbering.encodeBase _)
  apply List.map_congr_left
  intro k _
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using one_eq x i j e r op (j.equiv.symm k)

/-- A numerical row on an arbitrary larger tape bank with given tape numberings. -/
theorem row_eq (m : TM.Rule X Q I) (orig : ℕ × ℕ → Option (ℕ × ℕ))
    (source : ∀ s r, orig ((q.equiv s).val, ((i.arrow x).equiv r).val) =
      (m s r).map fun z => ((q.equiv z.1).val, ((i.arrow (x.prod CNumbering.move)).equiv z.2).val))
    (s : Q) (r : J → X) :
    row x.size j.size (i.all.map fun u => (j.equiv (e u)).val) orig
      ((q.equiv s).val, ((j.arrow x).equiv r).val) =
      (CommonTapes.rule e m s r).map fun z =>
        ((q.equiv z.1).val, ((j.arrow (x.prod CNumbering.move)).equiv z.2).val) := by
  change row _ _ (coordinates i j e) _ _ = _
  simp only [row, extract_eq, source, CommonTapes.rule, Option.map_map]
  cases m s (r ∘ e) with
  | none => rfl
  | some z =>
    exact congrArg some (congrArg (Prod.mk (q.equiv z.1).val) (expand_eq x i j e r z.2))

private theorem all_option {I : Type} (i : CNumbering I) :
    i.option.all = none :: i.all.map some := by
  change (List.finRange (i.size+1)).map (fun k => ((finSuccEquiv i.size) k).map i.equiv.symm) = _
  rw [List.finRange_succ, List.map_cons, List.map_map]
  simp only [finSuccEquiv_zero, Option.map_none, List.cons.injEq, true_and]
  unfold CNumbering.all
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  simp

open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (stackNames_eq)

variable {A : Type} [Fintype A] (a : CNumbering A) {R : ℕ} (hR : 0 < R)
    {p : Prog A} (hp : CommonRegisters.Within R p)

theorem positions_eq :
    positions (Prog.sites [] p |>.map (site (Pack.letter a))) =
      (Pack.stacks (Prog.sites [] p)).option.all.map
        (fun u => ((fixed R).equiv (CommonRegisters.indexEmbedding hR hp u)).val) := by
  unfold positions
  rw [stackNames_eq, all_option, List.map_cons, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  cases u with
  | none =>
    exact (Generator.StackRows.option_some (CNumbering.fin R).option none).trans
        (congrArg Nat.succ (Generator.StackRows.option_none (CNumbering.fin R))) |>.symm
  | some v =>
    let z : Fin R := ⟨v.val,CommonRegisters.used_lt hR hp v.property⟩
    exact ((Generator.StackRows.option_some (CNumbering.fin R).option (some z)).trans
        (congrArg Nat.succ (Generator.StackRows.option_some (CNumbering.fin R) z))).symm

/-- The actual bounded-register embedding uses one fixed bank of `R+2` tapes
for every compiled program satisfying the same register bound. -/
theorem padded (x : CNumbering X) (q : CNumbering Q)
    (m : TM.Rule X Q (Option (Prog.Ix (Prog.sites [] p))))
    (orig : ℕ × ℕ → Option (ℕ × ℕ))
    (source : ∀ s r, orig ((q.equiv s).val, (((Pack.stacks (Prog.sites [] p)).option.arrow x).equiv r).val) =
      (m s r).map fun z => ((q.equiv z.1).val,
        (((Pack.stacks (Prog.sites [] p)).option.arrow (x.prod CNumbering.move)).equiv z.2).val))
    (s : Q) (r : Option (Option (Fin R)) → X) :
    row x.size (R+2) (positions ((Prog.sites [] p).map (site (Pack.letter a)))) orig
      ((q.equiv s).val, (((fixed R).arrow x).equiv r).val) =
      (CommonTapes.rule (CommonRegisters.indexEmbedding hR hp) m s r).map fun z =>
        ((q.equiv z.1).val, (((fixed R).arrow (x.prod CNumbering.move)).equiv z.2).val) := by
  rw [positions_eq a hR hp]
  exact row_eq x q _ (fixed R) _ m orig source s r

end GeneratorSyntax.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPaddingEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computability of padding a variable tape set into a fixed register bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Padding

open CommonAlphabet IntegerMultiplication

variable {X : Type} [Primcodable X]

theorem primrec_positions : Primrec positions :=
  Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_map Pack.primrec_stackNames (Primrec.succ.comp Primrec.snd).to₂)

theorem primrec_extract {b r : X → ℕ} {ps : X → List ℕ} (hb : Primrec b) (hp : Primrec ps)
    (hr : Primrec r) : Primrec fun x => extract (b x) (ps x) (r x) :=
  CNumbering.primrec_encodeBase.comp hb (Primrec.list_map hp
    (CNumbering.primrec_digit (hb.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd).to₂)

theorem primrec_one {b r a j : X → ℕ} {ps : X → List ℕ} (hb : Primrec b) (hp : Primrec ps)
    (hr : Primrec r) (ha : Primrec a) (hj : Primrec j) :
    Primrec fun x => one (b x) (ps x) (r x) (a x) (j x) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.list_idxOf.comp hj hp) (Primrec.list_length.comp hp))
    (CNumbering.primrec_digit (Primrec.nat_mul.comp hb (Primrec.const 3)) ha
      (Primrec.list_idxOf.comp hj hp))
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 3)
      (CNumbering.primrec_digit hb hr hj)))

theorem primrec_expand {b n r a : X → ℕ} {ps : X → List ℕ} (hb : Primrec b) (hn : Primrec n)
    (hp : Primrec ps) (hr : Primrec r) (ha : Primrec a) :
    Primrec fun x => expand (b x) (n x) (ps x) (r x) (a x) :=
  CNumbering.primrec_encodeBase.comp (Primrec.nat_mul.comp hb (Primrec.const 3))
    (Primrec.list_map (Primrec.list_range.comp hn)
      (primrec_one (hb.comp Primrec.fst) (hp.comp Primrec.fst) (hr.comp Primrec.fst)
        (ha.comp Primrec.fst) Primrec.snd).to₂)

private theorem computable_extract {b r : X → ℕ} {ps : X → List ℕ}
    (hb : Computable b) (hp : Computable ps) (hr : Computable r) :
    Computable fun x => extract (b x) (ps x) (r x) :=
  (primrec_extract Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp.comp
    (hb.pair (hp.pair hr))

private theorem computable_expand {b n r a : X → ℕ} {ps : X → List ℕ} (hb : Computable b)
    (hn : Computable n) (hp : Computable ps) (hr : Computable r) (ha : Computable a) :
    Computable fun x => expand (b x) (n x) (ps x) (r x) (a x) :=
  (primrec_expand Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to_comp.comp
      (hb.pair (hn.pair (hp.pair (hr.pair ha))))

theorem computable_row {b n : X → ℕ} {ps : X → List ℕ} {orig : X → ℕ × ℕ → Option (ℕ × ℕ)}
    (hb : Computable b) (hn : Computable n) (hp : Computable ps) (ho : Computable₂ orig) :
    Computable₂ fun x => row (b x) (n x) (ps x) (orig x) := by
  let X' := X × (ℕ × ℕ)
  have reads : Computable fun v : X' => v.2.2 := Computable.snd.comp Computable.snd
  have request : Computable fun v : X' => (v.2.1, extract (b v.1) (ps v.1) v.2.2) :=
    (Computable.fst.comp Computable.snd).pair (computable_extract (hb.comp Computable.fst)
      (hp.comp Computable.fst) reads)
  apply Computable.option_map (ho.comp Computable.fst request)
  have idx : Computable fun z : X' × (ℕ × ℕ) => z.1.1 := Computable.fst.comp Computable.fst
  exact ((Computable.fst.comp Computable.snd).pair
    (computable_expand (hb.comp idx) (hn.comp idx) (hp.comp idx) (reads.comp Computable.fst)
      (Computable.snd.comp Computable.snd))).to₂

/-- Pad an effectively generated family of bounded-register programs. The state
and alphabet numberings pass through, and all members now share the same tapes. -/
theorem padded_family {A : Type} [Fintype A] (a : CNumbering A) {p : X → Prog A}
    (eff : Effective (Pack.letter a) p) {R : ℕ} (hR : 0 < R)
    (bound : ∀ k, CommonRegisters.Within R (p k))
    {B Q : X → Type} (b : ∀ k, CNumbering (B k)) (q : ∀ k, CNumbering (Q k))
    (m : ∀ k, TM.Rule (B k) (Q k) (Option (Prog.Ix (Prog.sites [] (p k)))))
    (orig : X → ℕ × ℕ → Option (ℕ × ℕ)) (hb : Computable fun k => (b k).size)
    (ho : Computable₂ orig)
    (source : ∀ k s r, orig k (((q k).equiv s).val,
        (((Pack.stacks (Prog.sites [] (p k))).option.arrow (b k)).equiv r).val) =
      (m k s r).map fun z => (((q k).equiv z.1).val,
        (((Pack.stacks (Prog.sites [] (p k))).option.arrow ((b k).prod CNumbering.move)).equiv z.2).val)) :
    let rows k := row (b k).size (R+2) (positions ((file (Pack.letter a) (p k)).2)) (orig k)
    Computable₂ rows ∧ ∀ k s r, rows k (((q k).equiv s).val,(((fixed R).arrow (b k)).equiv r).val) =
      (CommonTapes.rule (CommonRegisters.indexEmbedding hR (bound k)) (m k) s r).map fun z =>
        (((q k).equiv z.1).val, (((fixed R).arrow ((b k).prod CNumbering.move)).equiv z.2).val) :=
  ⟨computable_row hb (Computable.const _) (primrec_positions.to_comp.comp (Computable.snd.comp eff)) ho,
    fun k => padded a hR (bound k) (b k) (q k) (m k) (orig k) (source k)⟩

end GeneratorSyntax.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxEntry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective initial addresses of the closed-program compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Generator.SyntaxAddress

variable {A : Type} [Fintype A] (a : CNumbering A)

theorem start_val (p : Prog A) :
    ((pcs a (Prog.sites [] p)).equiv (start p)).val =
      rank (file (letter a) p).2 ([], key (letter a) p) + 1 := by
  exact Generator.StackRows.option_some _ _

omit [Fintype A] in
theorem zeroStack_val (U : List (Prog.Loc A)) :
    ((Pack.stacks U).equiv (zeroStack U)).val = rank (Prog.used U) 0 + 1 := by
  rw [zeroStack, Pack.stacks, Generator.StackRows.option_some, idx_rank]

variable {X : Type} [Primcodable X] {p : X → Prog A}

theorem computable_start (hp : Effective (letter a) p) :
    Computable fun x => ((pcs a (Prog.sites [] (p x))).equiv (start (p x))).val := by
  simp only [start_val]
  exact Computable.succ.comp (primrec_rank.to_comp.comp (Computable.snd.comp hp)
    ((Computable.const []).pair hp.key))

theorem computable_zeroStack (hp : Effective (letter a) p) :
    Computable fun x => ((Pack.stacks (Prog.sites [] (p x))).equiv (zeroStack _)).val := by
  simp only [zeroStack_val]
  exact Computable.succ.comp (primrec_rank.to_comp.comp hp.used (Computable.const 0))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.back_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.done_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.emit_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.scan_rank _root_.OAI.Computability.NearSquareRoot.Generator.ExpandRows.skip_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the numerically generated P192 machine

The physical rule, its initial state, and both public tape indices are explicit.
Consequently the bounded-run semantics applies to the same rule whose rows the
syntax compiler enumerates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet Schoolbook

variable {A : Type} [Fintype A] (p : Prog A)

/-- The exact trace cost includes the two tape phases and the final copy from register zero. -/
theorem released_run {input : List A} {r : Reg A} {n cap depth : ℕ}
    (run : Space.BoundedRun cap depth [] p (fun i => if i = 0 then input else []) n r) :
    let init : TM.Config (Data p) (Control p) (Index p) := ⟨entry p, loaded p input⟩
    let steps := 2*n + 1 + (r 0).length
    ∃ done, Trace (TM.advance (released p)) init steps done ∧ TM.advance (released p) done = none ∧
      TM.whole none ((r 0).map (symbol p)) (done.tape none) ∧
      VisitsAtMost (released p) init steps (((idxNumbering (UnitSites p)).size + 2)*(4*max cap depth+5)) := by
  classical
  let U := UnitSites p
  let : Fintype (Prog.Idx U) := Fintype.subtype (Prog.used U).toFinset (by simp)
  have good : Prog.Good U [] p := fun _ h => h
  have seg := run.compile_segment U good (fun i => by simp) []
  change Segment (Prog.compile U) (Prog.machine U (start p) _ []) n (Prog.machine U none r [])
    (max cap (([] : List (Prog.Ptr U)).length + depth)) at seg
  have origin : Prog.machine U (start p) (fun i => if i = 0 then input else []) [] =
      SM.origin (start p) (zeroStack U) (input.map Sum.inl) := by
    unfold Prog.machine SM.origin
    congr 1
    funext l
    cases l with
    | none => simp [zeroStack]
    | some j =>
      by_cases h : j.val = 0
      · have e : j = ⟨0, by simp [Prog.used]⟩ := Subtype.ext h
        simp [zeroStack, e]
      · have e : j ≠ ⟨0, by simp [Prog.used]⟩ := fun e => h (congrArg Subtype.val e)
        simp [zeroStack, h, e]
  rw [origin] at seg
  simp only [List.length_nil, Nat.zero_add] at seg
  have stop : SM.advance (Prog.compile U) (Prog.machine U none r []) = none := rfl
  obtain ⟨done, tr, halt, out, cells⟩ := complete_run_space (k := zeroStack U) seg.run stop seg.height
  have contents : (Prog.machine U none r []).stack (zeroStack U) = (r 0).map Sum.inl := rfl
  have card : Fintype.card (Option (Prog.Ix U)) = (idxNumbering U).size + 2 := by
    have h := Fintype.card_congr (idxNumbering U).equiv
    simp only [Fintype.card_fin] at h
    simp [Prog.Ix, h]
  simp only [contents, List.length_map, List.map_map, card] at tr out cells
  exact ⟨done,tr,halt,out,cells⟩

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical machines and transition tables of a register-bounded program family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet

variable {A : Type} [Fintype A] (a : CNumbering A)

theorem entry_rank (p : Prog A) :
    ((controlNum a p).equiv (entry p)).val = ((pcs a (UnitSites p)).equiv (start p)).val + 1 := by
  exact Generator.StackRows.option_some _ _

theorem symbol_rank (p : Prog A) (v : A) :
    ((dataNum a p).equiv (symbol p v)).val = (a.equiv v).val + 1 :=
  Generator.StackRows.option_some _ _

variable {R : ℕ} (hR : 0 < R)

variable (p : ℕ → Prog A) (hp : Effective (letter a) p) (bound : ∀ j, CommonRegisters.Within R (p j))

include hp in
/-- From a single computable syntax emitter, compute all finite widths and one
row evaluator on the common tape bank, including the final output-copy states. -/
theorem paddedRows :
    Computable (fun j => (dataNum a (p j)).size) ∧
    Computable (fun j => (controlNum a (p j)).size) ∧
    Computable (fun j => ((controlNum a (p j)).equiv (entry (p j))).val) ∧
    ∃ rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ), Computable₂ rows ∧
      ∀ j s r, rows j (((controlNum a (p j)).equiv s).val,
          (((Padding.fixed R).arrow (dataNum a (p j))).equiv r).val) =
        (paddedRule hR (p j) (bound j) s r).map (fun z =>
          (((controlNum a (p j)).equiv z.1).val,
          (((Padding.fixed R).arrow ((dataNum a (p j)).prod CNumbering.move)).equiv z.2).val)) := by
  obtain ⟨hs,hq,hi,ho,h⟩ := source_family a p hp
  obtain ⟨cs,ca,_,rows,correct⟩ := Generator.CompleteRows.compile_family _ _ _
    (fun j => zeroStack (UnitSites (p j))) _ _ hs hq hi (computable_zeroStack a hp) ho h
  obtain ⟨padded,ok⟩ := Padding.padded_family a hp hR bound (fun j => dataNum a (p j))
    (fun j => controlNum a (p j)) (fun j => released (p j)) _ ca rows correct
  refine ⟨ca,cs,?_,_,padded,ok⟩
  simp only [entry_rank]
  exact Computable.succ.comp (computable_start a hp)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a structured program from its generated ROM on a fixed tape bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication CommonAlphabet
variable {A : Type} [Fintype A] {R : ℕ} (hR : 0 < R) (p : Prog A)

include hR in
private theorem register_count (bound : CommonRegisters.Within R p) :
    (idxNumbering (UnitSites p)).size ≤ R := by
  let emb : Prog.Idx (UnitSites p) ↪ Fin R :=
    ⟨fun i => ⟨i.val,CommonRegisters.used_lt hR bound i.property⟩, fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_embedding ((idxNumbering (UnitSites p)).equiv.symm.toEmbedding.trans emb)

/-- A register-bounded run starts at the literal loaded tape configuration and
halts with the entire result on the dedicated output tape. Its space bound
depends on the shared register cutoff and the run's two stack bounds. -/
theorem padded_run (bound : CommonRegisters.Within R p) {xs : List A} {r : Reg A} {n cap depth : ℕ}
    (run : Space.BoundedRun cap depth [] p (fun i => if i = 0 then xs else []) n r) :
    let m := paddedRule hR p bound
    let init := loadedConfig (entry p) none (inputWords hR p xs)
    let steps := 2*n + 1 + (r 0).length
    ∃ done, Trace (TM.advance m) init steps done ∧ TM.advance m done = none ∧
      TM.whole none ((r 0).map (symbol p)) (done.tape none) ∧
      VisitsAtMost m init steps ((R+2)*(4*max cap depth+6)) := by
  let e := CommonRegisters.indexEmbedding hR bound
  let cells := ((idxNumbering (UnitSites p)).size+2)*(4*max cap depth+5)
  obtain ⟨y,tr,stop,written,area⟩ := released_run p run
  obtain ⟨load,done,hl,he,htr,hstop,hout,harea⟩ :=
    CommonTapes.run_on_common_tapes e (released p) none (inputTape p) none (entry p)
      (xs.map (symbol p)) ((r 0).map (symbol p)) _ cells
      ⟨loaded p xs, y, by simp [loaded], fun i hi => by simp [loaded,hi], tr, stop, written, area⟩
  have hin : e (inputTape p) = fixedInput hR := rfl
  have eq : load = fun j => TM.Tape.loaded none (inputWords hR p xs j) := by
    funext j
    by_cases h : j = fixedInput hR
    · rw [← hin] at h
      subst j
      simpa only [inputWords, hin, ↓reduceIte] using hl
    · simpa only [inputWords, h, ↓reduceIte] using he j (by simpa only [hin] using h)
  rw [eq] at htr harea
  refine ⟨done,htr,hstop,hout,?_⟩
  obtain ⟨F,size,cover⟩ := harea
  refine ⟨F,size.trans ?_,cover⟩
  have count := register_count hR p bound
  have step := Nat.mul_le_mul_right (4*max cap depth+5) (Nat.add_le_add_right count 2)
  simp only [Fintype.card_option, Fintype.card_fin]
  dsimp only [cells]
  rw [Nat.mul_succ (R+2) (4*max cap depth+5)]
  omega

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxPublicRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing generated P192 programs on raw operand tapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet
open IntegerMultiplication.Code (Cmd Ltr)
variable [Fintype Ltr] {R : ℕ} (hR : 0 < R)

private theorem input_eq (p : Cmd) (x y : List Bool) :
    inputWords hR p (rawPair x y) =
      Pipeline.sourceLoad (fun b => symbol p (.bit b)) (symbol p .sep) (fixedInput hR) x y := by
  funext i
  by_cases h : i = fixedInput hR
  · subst i
    simp [inputWords, Pipeline.sourceLoad, Pipeline.load, rawPair, Pipeline.srcWord,
      Function.comp_def]
  · simp [inputWords, Pipeline.sourceLoad, Pipeline.load, h]

private theorem source_run (p : Cmd) (bound : CommonRegisters.Within R p) (x y z : List Bool)
    {r : Reg Ltr} {n cap depth : ℕ}
    (run : Space.BoundedRun cap depth [] p (fun i => if i = 0 then rawPair x y else []) n r)
    (out : r 0 = z.map Ltr.bit) :
    let m := paddedRule hR p bound
    let bit := fun b => symbol p (.bit b)
    let init := loadedConfig (entry p) none (Pipeline.sourceLoad bit (symbol p .sep) (fixedInput hR) x y)
    let steps := 2*n+1+z.length
    ∃ done, Trace (TM.advance m) init steps done ∧ TM.advance m done = none ∧
      TM.whole none (z.map bit) (done.tape none) ∧
      VisitsAtMost m init steps ((R+2)*(4*max cap depth+6)) := by
  simpa only [input_eq, out, List.length_map, List.map_map, Function.comp_def] using
    padded_run hR p bound run

private theorem decode_blank (p : Cmd) :
    Generator.PublicProgram.decode (dataNum ltrNumbering p) (fun b => symbol p (.bit b)) none = none :=
  Generator.PublicProgram.decode_blank _ _ _ (fun _ => nofun)

private theorem decode_bit (p : Cmd) (b : Bool) :
    Generator.PublicProgram.decode (dataNum ltrNumbering p) (fun v => symbol p (.bit v))
      (symbol p (.bit b)) = some b :=
  Generator.PublicProgram.decode_bit _ _ (by simp [symbol]) b

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxMultiplication
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective raw-tape interfaces for named multiplication bodies

The time and space certificates refer to the same command whose syntax is
emitted. The two fixed interfaces use only register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code Space CommonRegisters

theorem effective_multiplyWrap [Fintype Ltr] {X : Type} [Primcodable X] {p : X → Cmd}
    (h : Effective ltr p) : Effective ltr (fun j => multiplyWrap (p j)) :=
  (effective_const ltr Schoolbook.loadCmd).join (h.join (effective_const ltr Schoolbook.unloadCmd))

open _root_.OAI.Computability.IntegerMultiplication.Interface (inList)
open _root_.OAI.Computability.IntegerMultiplication.Interface (go)
open _root_.OAI.Computability.IntegerMultiplication.Interface (codeX)
open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (outList)

private theorem raw_height (s : List Ltr) (j : ℕ) : (Schoolbook.raw s j).length ≤ s.length := by
  by_cases h : j = 0 <;> simp [Schoolbook.raw,h]

/-- Physical input/output wrappers for one bounded run at one width. The
space allowance can depend arbitrarily on the operands. -/
theorem multiplyWrap_at {p : Cmd} {C allowance time : ℕ}
    (i : MultiplicationInput) (z : List Bool) (length : z.length = 2*i.width)
    (body : BoundedFits [] p (pile 0 (send i.operands) (fun _ => []))
      (pile 0 (send z) (fun _ => [])) (C*(time+1)) (C*(allowance+1)) (C*(allowance+1))) :
    let n := i.width
    let cap := C*(allowance+1)+64*(n+1)
    ∃ t ≤ (C+46)*(time+n+1), BoundedRun cap cap [] (multiplyWrap p)
      (Schoolbook.raw (rawPair i.operands.1 i.operands.2)) t (Schoolbook.raw (z.map Ltr.bit)) := by
  let n := i.width
  let x := i.operands.1
  let y := i.operands.2
  have hx : x.length = n := rfl
  have hy : y.length = n := i.val.property.symm
  let cap := C*(allowance+1)+64*(n+1)
  let src := rawPair x y
  have hload := Schoolbook.load_run x y []
  have loadHeight (j : ℕ) : (Schoolbook.raw src j).length + (17+11*(x.length+y.length)) ≤ cap := by
    apply (Nat.add_le_add_right (raw_height _ _) _).trans
    simp only [src,CommonAlphabet.Pipeline.srcWord,List.length_append,List.length_cons,
      List.length_map,hx,hy]
    dsimp only [cap]
    omega
  have loadDepth : 17+11*(x.length+y.length)+1 ≤ cap := by
    dsimp only [cap]
    rw [hx,hy]
    omega
  have load := BoundedRun.clock (depth := 17+11*(x.length+y.length)) hload loadHeight le_rfl
  obtain ⟨u,hu,core⟩ := body
  simp only [Schoolbook.letters_pile_empty] at core
  change u ≤ C*(time+1) at hu
  have core' := core.mono (show C*(allowance+1) ≤ cap by dsimp only [cap]; omega) le_rfl
  have encodedLength : (send z).spell.length = 4*n+1 := by
    rw [Tree.spell_length]
    change size _ = _
    rw [Bits.size_word,length]
    dsimp only [n]
    omega
  have endHeight (j : ℕ) : (Schoolbook.raw (send z).spell j).length + (6+12*z.length) ≤ cap := by
    have h := raw_height (send z).spell j
    rw [encodedLength] at h
    change z.length = 2*n at length
    rw [length]
    dsimp only [cap]
    omega
  have unload := BoundedRun.clock (cap := cap) (depth := cap) (Schoolbook.unload_run z [])
    endHeight (by change z.length = 2*n at length; rw [length]; dsimp only [cap]; omega)
  have all := load.join (core'.join unload (by dsimp only [cap,n]; omega)) loadDepth
  refine ⟨_,?_,all⟩
  change z.length = 2*n at length
  rw [hx,hy,length]
  change _ ≤ (C+46)*(time+n+1)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hu ⊢
  omega

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitArenaBody
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication bodies with a width-dependent space allowance -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code Space

theorem multiplyWrap_arena_run {p : Cmd} {T S : ℕ → ℕ} {C : ℕ} {z : MultiplicationInput → List Bool}
    (body : ArenaBody p T S C z) (i : MultiplicationInput) (length : (z i).length = 2*i.width) :
    let n := i.width
    let cap := (C+64)*(S n+n+1)
    ∃ t ≤ (C+46)*(T n+n+1), BoundedRun cap cap [] (multiplyWrap p)
      (Schoolbook.raw (rawPair i.operands.1 i.operands.2)) t (Schoolbook.raw ((z i).map Ltr.bit)) := by
  have run := body i [] (fun _ => []) 0 (by intro j; rfl)
  simp only [Nat.zero_add] at run
  obtain ⟨t,time,h⟩ := multiplyWrap_at i (z i) length run
  have space : C*(S i.width+1)+64*(i.width+1) ≤ (C+64)*(S i.width+i.width+1) := by
    have ha := Nat.mul_le_mul_left C (show S i.width+1 ≤ S i.width+i.width+1 by omega)
    have hb := Nat.mul_le_mul_left 64 (show i.width+1 ≤ S i.width+i.width+1 by omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add ha hb
  exact ⟨t,time,h.mono space space⟩

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct public machines for register-bounded digit commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet
open IntegerMultiplication.Code (Cmd Ltr)

variable [Fintype Ltr]

theorem computable_digitSize {R : ℕ} (hR : 0 < R) (p : ℕ → Cmd)
    (eff : Effective ltr p) (bound : ∀ j, CommonRegisters.Within R (p j)) :
    Computable fun j => (digitNum R (p j)).size := by
  obtain ⟨ha,hq,_⟩ := paddedRows ltrNumbering hR p eff bound
  let a := fun j => dataNum ltrNumbering (p j)
  let q := fun j => controlNum ltrNumbering (p j)
  let c := fun j => blockCode ltrNumbering (p j)
  have hw : Computable fun j => (c j).width := ha
  have hctrl := (Generator.Phase.states a q (Padding.fixed R) (fun j => (c j).width) ha hq hw).size_eff
  open Generator.PipelineRows in
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (computable_expand_size a c ha hw) (computable_align_size _ hctrl))
    (computable_compact_size c hw)

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource bounds for a literal multiplication digit call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open CommonAlphabet

theorem digitProduct_val (z : MultiplicationInput → List Bool) (v : ChunkTask.EqualWords) :
    digitProduct z v.val = z ⟨⟨v.val,v.property.1⟩,v.property.2⟩ :=
  dite_eq_left v.property

open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (source_run)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (decode_blank)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (decode_bit)

private theorem literal_time {A : Type} (c : CommonAlphabet.Code A) (H t : ℕ) (x y z : List Bool) :
    Pipeline.expandSteps c.width x y+1+(2*clock c t+3)+1+Pipeline.compactSteps c.width z ≤
      (32*(c.width+H+1))*(t+x.length+y.length+z.length+1) := by
  dsimp only [Pipeline.expandSteps,Pipeline.compactSteps,clock]
  ring_nf
  omega

private theorem literal_space (w H S : ℕ) (x y z : List Bool) :
    2*(Pipeline.expandSteps w x y+1)+H+(2*((2*(1+5*w)+1)*S)+H)+(2*(Pipeline.compactSteps w z+1)+H) ≤
      (32*(w+H+1))*(S+x.length+y.length+z.length+1) := by
  dsimp only [Pipeline.expandSteps,Pipeline.compactSteps]
  ring_nf
  omega

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitArena
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Digit machine execution for a width-dependent stack-space bound -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open CommonAlphabet

open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (source_run)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (decode_blank)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (decode_bit)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (literal_time)
open _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack (literal_space)

/-- A width-dependent stack budget passes through the literal input, execution and
output phases with an additive linear term for the operand and result tapes. -/
theorem digit_computes_arena [Fintype Ltr] {R : ℕ} (hR : 0 < R) {p : Cmd} (bound : CommonRegisters.Within R p)
    {T S : ℕ → ℕ} {C : ℕ} {z : MultiplicationInput → List Bool}
    (body : ArenaBody p T S C z) (length : ∀ i, (z i).length = 2*i.width) :
    ∃ E : ℕ, 0 < E ∧ StagingCall.Computes
      (digitMachine hR (multiplyWrap p) (within_multiplyWrap hR bound))
      (digitEntry R (multiplyWrap p)) (digitProduct z) (fun n => E*(T n+n+1)) (fun n => E*(S n+n+1)) := by
  let cmd := multiplyWrap p
  let c := blockCode ltrNumbering cmd
  let H := Fintype.card (Pipeline.Index (Option (FixedTapes R)))
  let F := 32*(c.width+H+1)
  let D := C+64
  let K := 2*(C+46)+8
  let L := (R+2)*(4*D+6)+5
  let E := F*max K L
  refine ⟨E,Nat.mul_pos (by dsimp [F]; omega)
    (lt_of_lt_of_le (show 0 < K by dsimp [K]; omega) (le_max_left _ _)),?_⟩
  intro v
  let i : MultiplicationInput := ⟨⟨v.val,v.property.1⟩,v.property.2⟩
  let n := v.val.1.length
  have hx : i.operands.1.length = n := rfl
  have hy : i.operands.2.length = n := v.property.1.symm
  have hz : (z i).length = 2*n := length i
  obtain ⟨u,ub,wrapped⟩ := multiplyWrap_arena_run body i (length i)
  obtain ⟨done,tr,halt,word,area⟩ :=
    source_run hR cmd (within_multiplyWrap hR bound) i.operands.1 i.operands.2 (z i) wrapped
      (Schoolbook.raw_zero _)
  obtain ⟨t,y,time,hist,stop,output,space⟩ :=
    Pipeline.literal_from_source c (fun b => symbol cmd (.bit b)) (symbol cmd .sep) none
      (oneHot_blank _ _) _ (decode_blank cmd) (decode_bit cmd) (fixedInput hR) none
      (paddedRule hR cmd (within_multiplyWrap hR bound)) (entry cmd)
      i.operands.1 i.operands.2 (z i) done tr halt word area
  have time' := time.trans (literal_time c H _ _ _ _)
  have timeIn : 2*u+1+(z i).length+i.operands.1.length+i.operands.2.length+(z i).length+1 ≤
      K*(T n+n+1) := by
    rw [hz,hx,hy]
    change u ≤ (C+46)*(T n+n+1) at ub
    dsimp only [K]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have totalTime := time'.trans (Nat.mul_le_mul_left F timeIn)
  have totalTime' : t ≤ E*(T n+n+1) := totalTime.trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F (le_max_left K L)))
  refine ⟨t,totalTime',y,hist,stop,?_,?_⟩
  · rwa [digitProduct_val]
  · obtain ⟨cells,count,cover⟩ := space
    refine ⟨cells,count.trans ?_,cover⟩
    apply (literal_space c.width H _ i.operands.1 i.operands.2 (z i)).trans
    have emptyBound : (R+2)*(4*(D*(S n+n+1))+6)+n+n+2*n+1 ≤ L*(S n+n+1) := by
      dsimp only [L]
      ring_nf
      omega
    simp only [hx,hy,hz,max_self]
    exact (Nat.mul_le_mul_left F emptyBound).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F (le_max_right K L)))

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxDigitRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerically effective physical rows of a family of digit commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax.Pack
open IntegerMultiplication CommonAlphabet
open IntegerMultiplication.Code (Cmd Ltr)

variable [Fintype Ltr] {R : ℕ}

/-- The local rule's actual control numbering gives both its serialized row
addresses and the computable number of rows needed by a caller. -/
theorem digitRows (hR : 0 < R) (p : ℕ → Cmd) (eff : Effective ltr p)
    (bound : ∀ j, CommonRegisters.Within R (p j)) :
    Computable (fun j => (digitNum R (p j)).size) ∧
    Computable (fun j => ((digitNum R (p j)).equiv (digitEntry R (p j))).val) ∧
    Generator.EffectiveRows CNumbering.publicLetter (digitIndexNum R) (fun j => digitNum R (p j))
      (fun j => digitMachine hR (p j) (bound j)) := by
  obtain ⟨ha,hq,he,rows,hr,correct⟩ := paddedRows ltrNumbering hR p eff bound
  have literal (v : Ltr) :
      Computable fun j => ((dataNum ltrNumbering (p j)).equiv (symbol (p j) v)).val := by
    simp only [symbol_rank]
    exact Computable.const _
  have blank : Computable fun j => ((dataNum ltrNumbering (p j)).equiv none).val := by
    simp only [blank_rank]
    exact Computable.const 0
  refine ⟨computable_digitSize hR p eff bound,(Computable.const 0).of_eq (fun j => (digitEntry_rank R (p j)).symm),?_⟩
  exact Generator.PublicProgram.effective_rows (fun j => dataNum ltrNumbering (p j))
    (fun j => controlNum ltrNumbering (p j)) (Padding.fixed R)
    (fun j v => symbol (p j) (.bit v)) (fun j => symbol (p j) .sep) (fun _ => none)
    (fixedInput hR) none (fun j => paddedRule hR (p j) (bound j)) (fun j => entry (p j))
    ha hq (literal (.bit false)) (literal (.bit true)) (literal .sep) blank he rows hr correct

end GeneratorSyntax.Pack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local four-letter digit rules for the released multiplication candidate family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.ArenaFiles

open IntegerMultiplication CommonAlphabet GeneratorSyntax.Pack

variable {T S : ℕ → ℕ → ℕ} (f : ArenaFiles T S)

/-- The released family supplies the addresses and physical rows of every
digit machine, together with the resources for the canonical product call. -/
theorem digits_q684_oai :
    Computable (fun j => (f.digitStates j).size) ∧
    Computable (fun j => ((f.digitStates j).equiv (f.digitStart j)).val) ∧
    Generator.EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex f.digitBank)
      f.digitStates f.digitRule ∧
    ∀ j, ∃ E : ℕ, 0 < E ∧ StagingCall.Computes (f.digitRule j) (f.digitStart j) Lea.answer
      (fun n => E*(T j n+n+1)) (fun n => E*(S j n+n+1)) := by
  obtain ⟨size,start,rows⟩ := digitRows f.positive (fun j => multiplyWrap (f.cmd j))
    (effective_multiplyWrap f.effective) (fun j => within_multiplyWrap f.positive (f.bounded j))
  refine ⟨size,start,rows,fun j => ?_⟩
  obtain ⟨E,pos,run⟩ := digit_computes_arena f.positive (f.bounded j) (f.body j) (fun i => Lea.date_length i.operands)
  exact ⟨E,pos,fun v => by simpa only [digitProduct_val] using run v⟩

end FixedCandidate.ArenaFiles

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digits_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digits_q684_oai
