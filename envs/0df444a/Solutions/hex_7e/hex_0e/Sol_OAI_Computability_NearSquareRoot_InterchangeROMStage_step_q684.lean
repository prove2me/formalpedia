-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMStage.step_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:57.714482+00:00
-- url     : https://prove2.me/submissions/06bda62a-8856-4de8-b1a5-24dc176febff

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

theorem give (b : Bool) (r : Deck) (i : ℕ) (env : Env) {cap depth : ℕ}
    (hc : DeckCap cap (pile i (.atom b) r)) :
    BoundedFits env (Code.give i b) r (pile i (.atom b) r) 1 cap depth := by
  refine ⟨1, le_rfl, ?_⟩
  rw [letters_pile]
  apply BoundedRun.push
  simpa [DeckCap, letters_pile, Tree.spell] using hc

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestResolve
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing recursive calls on the bounded P192 stack machine

One fixed command serves all requests of a recursive family. The step proof
may call its body on lower-height requests with arbitrary parked decks.
The outer tie adds one transition and reuses the body's stack bounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code Space

variable {X : Type*}

open IntegerMultiplication.Loom

theorem le_childPeak (budget : X → ℕ) {y : X} {children : List X}
    (hy : y ∈ children) : budget y ≤ childPeak budget children := by
  induction children with
  | nil => simp at hy
  | cons z rest ih =>
    change budget y ≤ max (budget z) (childPeak budget rest)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

theorem childPeak_le (budget : X → ℕ) (children : List X) (bound : ℕ)
    (h : ∀ y ∈ children, budget y ≤ bound) : childPeak budget children ≤ bound := by
  induction children with
  | nil => exact Nat.zero_le _
  | cons z rest ih =>
    exact max_le (h z List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem z hy))

open InterchangeBatch

open IntegerMultiplication.Strip

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

/-- A single absolute linear clock works for the whole family of projections. -/
theorem cell_fits {K : Type} (v : K → Tree) (xs : List K) (n : ℕ) (k : K)
    (hk : xs[n]? = some k) (env : Env) (r : Deck) :
    Fits env (cellCommand n) (pile 0 (Task.forest v xs) r) (pile 0 (v k) r)
      (90 * (Task.forest v xs).count) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst a
      let tail := Task.forest v xs
      have a := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide)
        (v k) env (pile 0 tail r)
      rw [pile_comm 1 _ r 0 _ (by decide)] at a
      have b := fits_discard 0 tail env (pile 1 (v k) r)
      have c := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (v k) env r
      apply (fits_pair (a.join (b.join c))).mono
      simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one, tail]
      omega
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      have rem := ih xs (by simpa using hk)
      have drop := fits_discard 0 (v a) env (pile 0 (Task.forest v xs) r)
      apply (fits_pair (drop.join rem)).mono
      simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
      omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register column of a serialized matrix of P192 trees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem count_le_forest {K : Type} (v : K → Tree) {xs : List K} {k : K}
    (h : k ∈ xs) : (v k).count ≤ (Task.forest v xs).count := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [Task.forest_cons, Tree.count]
    rcases List.mem_cons.mp h with h | h
    · subst k
      omega
    · have := ih h
      omega

private theorem forest_rows {K : Type} (rows : List K) (p q : K → Tree) (op : Cmd)
    (h : ∀ k, (q k).count ≤ (p k).count)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (90 * (p k).count))
    (env : Env) (r : Deck) :
    Fits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (190 * (Task.forest p rows).count) := by
  let G := rowBody op :: env
  induction rows generalizing r with
  | nil =>
    exact (fits_bit (b := false) (c := give 0) (fits_give false ..)).mono
      (by simp [Tree.count])
  | cons x xs ih =>
    have process := hc x G (pile 0 (Task.forest p xs) r)
    have send := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest p xs) r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at send
    have recurse := (ih (pile 1 (q x) r)).again0
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at recurse
    have back := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest q xs) r)
    apply (fits_pair (process.join (send.join (recurse.join (back.join (fits_pack _ _ r 0 G)))))).mono
    have := h x
    simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- A column projection reads the matrix once with a uniform linear clock,
irrespective of both dimensions and of the selected field. -/
theorem column_fits {K A : Type} [DecidableEq K] (columns : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) :
    Fits env (columnCommand (columns.explore.idxOf k)) (pile 0 (stripe rows (stripe columns ∘ v)) r)
      (pile 0 (stripe rows (fun a => v a k)) r) (191 * (stripe rows (stripe columns ∘ v)).count) := by
  let p := stripe columns ∘ v
  let q := fun a => v a k
  have small (a) : (q a).count ≤ (p a).count := by
    simpa only [p, q, Function.comp_apply, stripe_simple] using count_le_forest (v a) (columns.complete k)
  have cell (a env r) : Fits env (cellCommand (columns.explore.idxOf k))
      (pile 0 (p a) r) (pile 0 (q a) r) (90 * (p a).count) := by
    simpa only [p, q, Function.comp_apply, stripe_simple] using
      cell_fits (v a) columns.explore _ k (List.getElem?_idxOf (columns.complete k)) env r
  have run := (forest_rows rows.explore p q _ small cell env r).tie
  change Fits _ _ (pile 0 (stripe rows p) _) (pile 0 (stripe rows q) _) _
  simp only [stripe_simple] at ⊢
  apply run.mono
  have h := (Task.forest p rows.explore).count_pos
  change 190 * (Task.forest p rows.explore).count + 1 ≤ 191 * (Task.forest p rows.explore).count
  omega

theorem column_bounded {K A : Type} [DecidableEq K] (columns : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let V := (stripe rows (stripe columns ∘ v)).count
    BoundedFits env (columnCommand (columns.explore.idxOf k)) (pile 0 (stripe rows (stripe columns ∘ v)) r)
      (pile 0 (stripe rows (fun a => v a k)) r) (191 * V) (base + 192 * V) (191 * V) := by
  have ht := column_fits columns rows v k env r
  refine BoundedFits.of_fits ht (fun i => ?_) le_rfl
  have h := hr.pile 0 (stripe rows (stripe columns ∘ v)) i
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-register builder for varying finite P192 series

Register one holds a single reusable copy of the source. The program visits
the selected fields in reverse order and accumulates their forest on register
zero. Scratch storage is reused after each field; only the final result,
source and largest single-field allowance enter its space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

variable {K : Type}

private theorem past_le (q : K → Tree) (l : List K) (past : Tree) :
    past.count ≤ (appendForest q l past).count := by
  induction l generalizing past with
  | nil => rfl
  | cons a l ih =>
    have h := ih (.fork (q a) past)
    change _ ≤ (appendForest q l (.fork (q a) past)).count
    simp only [Tree.count] at h
    omega

private theorem append_reverse (q : K → Tree) (l : List K) :
    appendForest q l.reverse (.atom false) = Task.forest q l := by
  simp only [appendForest, List.foldl_reverse, Task.forest]

private theorem build_bounded
    (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ a r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) D)
    (l : List K) (past : Tree) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (build op l) (pile 1 v (pile 0 past r))
      (pile 1 v (pile 0 (appendForest q l past) r))
      (costSum (fun a => 45 * v.count + t a + 7) l + 1)
      (base + 60 * v.count + (appendForest q l past).count + S + 5) (60 * v.count + D + 5) := by
  induction l generalizing past with
  | nil =>
    have h := (hr.pile 0 past).pile 1 v
    exact BoundedFits.pass (r := pile 1 v (pile 0 past r)) (fun i => by
      have := h i
      change _ ≤ base + 60 * v.count + past.count + S + 5
      omega)
  | cons a l ih =>
    let next := Tree.fork (q a) past
    let final := appendForest q l next
    let cap := base + 60 * v.count + final.count + S + 5
    let depth := 60 * v.count + D + 5
    have big := past_le q l next
    change (q a).count + past.count + 1 ≤ final.count at big
    have copy := fits_clone (i := 1) (j := 0) (u := 2) (by decide) (by decide) (by decide)
      v env (pile 0 past r)
    have hc := BoundedFits.of_fits copy (cap := cap) (depth := depth - 3)
      (fun i => by have := (hr.pile 0 past |>.pile 1 v) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    rw [pile_comm 1 v _ 0 v (by decide), pile_comm 1 v r 0 past (by decide)] at hc
    have hchild := (child a _ _ ((hr.pile 1 v).pile 0 past)).mono le_rfl
      (show base + v.count + past.count + S ≤ cap by dsimp [cap]; omega)
      (show D ≤ depth - 3 by dsimp [depth]; omega)
    have pk := fits_pack (q a) past (pile 1 v r) 0 env
    have hp := BoundedFits.of_fits pk (cap := cap) (depth := depth - 2)
      (fun i => by have := ((hr.pile 1 v |>.pile 0 past).pile 0 (q a)) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    have inner := hc.join (hchild.join hp (by dsimp [depth]; omega)) (by dsimp [depth]; omega)
    have tail := ih next
    rw [pile_comm 1 v r 0 next (by decide)] at tail
    -- The height and contents of the reusable input bank are identical at the join.
    rw [pile_comm 1 v r 0 past (by decide)]
    apply (inner.join tail (by dsimp [depth]; omega)).mono
    · simp only [costSum_cons]
      omega
    · rfl
    · rfl

/-- The input is parked only once. The register count and the space overhead
are uniform in the number of compiled fields. -/
theorem series_bounded_at (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ a r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) D)
    (l : List K) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (seriesCommand op l) (pile 0 v r) (pile 0 (Task.forest q l) r)
      (seriesClock v.count t l) (base + 60 * v.count + (Task.forest q l).count + S + 10)
      (60 * v.count + D + 10) := by
  let out := Task.forest q l
  let cap := base + 60 * v.count + out.count + S + 10
  let depth := 60 * v.count + D + 10
  have mv := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) v env r
  have hm := BoundedFits.of_fits mv (cap := cap) (depth := depth - 1)
    (fun i => by have := hr.pile 0 v i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  have one := fits_give false (pile 1 v r) 0 env
  have hg := BoundedFits.of_fits one (cap := cap) (depth := depth - 1)
    (fun i => by have := hr.pile 1 v i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  have hb := build_bounded op v q t S D env child l.reverse (.atom false) r base hr
  rw [append_reverse, pile_comm 1 v r 0 (.atom false) (by decide)] at hb
  have hb' := hb.mono le_rfl (show _ ≤ cap by dsimp [cap, out]; omega)
    (show _ ≤ depth - 1 by dsimp [depth]; omega)
  have clean := fits_discard 1 v env (pile 0 out r)
  have hd := BoundedFits.of_fits clean (cap := cap) (depth := depth)
    (fun i => by have := ((hr.pile 0 out).pile 1 v) i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  apply (hm.join (hg.join (hb'.join hd (by dsimp [depth]; omega)) (by dsimp [depth]; omega))
    (by dsimp [depth]; omega)).mono _ le_rfl le_rfl
  simp only [seriesClock, costSum, List.map_reverse, List.sum_reverse]
  omega

theorem series_bounded (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S : ℕ)
    (child : ∀ a env r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) S)
    (l : List K) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (seriesCommand op l) (pile 0 v r) (pile 0 (Task.forest q l) r)
      (seriesClock v.count t l) (base + 60 * v.count + (Task.forest q l).count + S + 10)
      (60 * v.count + S + 10) :=
  series_bounded_at op v q t S S env (fun a => child a env) l r base hr

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the numbered source rows of an interchange route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

variable {M : Type}

theorem underHeader_fits (header input output : Tree) (c : Cmd) (t : ℕ) (env : Env)
    (run : ∀ deck, Fits env c (pile 0 input deck) (pile 0 output deck) t) (deck : Deck) :
    Fits env (underHeader c) (pile 0 (.fork header input) deck)
      (pile 0 (.fork header output) deck) (84 * header.count + t + 11) := by
  have start := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide)
    header env (pile 0 input deck)
  have finish := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide)
    header env (pile 0 output deck)
  rw [pile_comm 1 _ deck 0 _ (by decide)] at start finish
  exact (fits_pair (start.join ((run _).join (finish.join (fits_pack _ _ _ _ _))))).mono (by omega)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

private theorem build_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    build c (xs.map f) = build (c ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,build,Function.comp_apply,ih]

theorem series_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    seriesCommand c (xs.map f) = seriesCommand (c ∘ f) xs := by
  simp only [seriesCommand,← List.map_reverse,build_map]

private theorem forest_map {A B : Type} (out : B → Tree) (f : A → B) (xs : List A) :
    Task.forest out (xs.map f) = Task.forest (out ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,Task.forest_cons,Function.comp_apply,ih]

private theorem field {S D t : ℕ} (header : Tree) (xs : List Tree) (j : ℕ) (m : M)
    (y : Tree) (hj : j < xs.length) (moveRow : M → Cmd) (env : Env)
    (hc : ∀ r base, DeckCap base r →
      BoundedFits env (moveRow m) (pile 0 (.fork header (source xs j)) r) (pile 0 y r)
        t (base + S) D)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (routePart moveRow (some (j,m))) (pile 0 (packet header xs) r) (pile 0 y r)
      (100 * ((packet header xs).count + 1) + t)
      (base + 101 * ((packet header xs).count + 1) + S) (101 * ((packet header xs).count + 1) + D) := by
  have hx : xs[j]? = some (source xs j) := by simp [source,hj]
  let v := packet header xs
  have select := underHeader_fits header (Task.forest id xs) (source xs j) _ _ env
    (cell_fits id xs j _ hx env) r
  have htime : 84 * header.count + 90 * (Task.forest id xs).count + 11 ≤ 99*(v.count+1) := by
    simp [v,packet,Tree.count]
    omega
  have hs := BoundedFits.of_fits (select.mono htime)
    (cap:=base+101*(v.count+1)+S) (depth:=99*(v.count+1))
    (fun i => by have := hr.pile 0 v i; change (letters (pile 0 v r) i).length + _ ≤ _; omega) le_rfl
  have arrive := (hc r base hr).mono le_rfl (by omega : base+S ≤ base+101*(v.count+1)+S)
    (show D ≤ 101*(v.count+1)+D from by omega)
  have := Tree.count_pos v
  exact (hs.join arrive (by omega)).mono (by change _ ≤ 100*(v.count+1)+t; omega) le_rfl le_rfl

private theorem route_sum {K : Type} (u : ℕ) (t : K → ℕ) (l : List K) :
    costSum (fun a => u + t a) l = u * l.length + costSum t l := by
  induction l with
  | nil => simp [costSum]
  | cons a l ih => simp only [costSum_cons,List.length_cons,Nat.mul_succ,ih]; omega

/-- Each supplied child clock occurs exactly once in the compiled bank clock.
The peak data volume uses the input, output, and the largest child allowance. -/
theorem route_bounded {K : Type} (header : Tree) (xs : List Tree) (steps : List K)
    (sel : K → ℕ × M) (moveRow : M → Cmd) (out : K → Tree)
    (t : K → ℕ) (S D : ℕ) (env : Env)
    (index : ∀ k, (sel k).1 < xs.length)
    (child : ∀ k r base, DeckCap base r →
      BoundedFits env (moveRow (sel k).2) (pile 0 (.fork header (source xs (sel k).1)) r)
        (pile 0 (out k) r) (t k) (base+S) D)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let v := packet header xs
    let w := Tree.fork header (Task.forest out steps)
    BoundedFits env (routeCommand moveRow (steps.map sel)) (pile 0 v r) (pile 0 w r)
      ((steps.length + 2) * (160 * (v.count + 1)) + costSum t steps)
      (base + 170 * (v.count+1) + w.count + S) (170 * (v.count+1) + D) := by
  let v := packet header xs
  let w := Tree.fork header (Task.forest out steps)
  let l := none :: steps.map some
  let part := routePart moveRow ∘ Option.map sel
  let q : Option K → Tree := Option.elim' header out
  let time : Option K → ℕ := fun a => 100*(v.count+1) + a.elim 0 t
  have run : ∀ a dr b, DeckCap b dr → BoundedFits env (part a) (pile 0 v dr)
      (pile 0 (q a) dr) (time a) (b+(101*(v.count+1)+S)) (101*(v.count+1)+D) := by
    rintro (_ | a) dr b hb
    · have h := cell_fits id (header::xs) 0 header rfl env dr
      change Fits env _ (pile 0 v _) (pile 0 header _) (90*v.count) at h
      apply (BoundedFits.of_fits h (cap:=b+(101*(v.count+1)+S)) (depth:=101*(v.count+1)+D)
        (fun i => by have := hb.pile 0 v i; omega) (by omega)).mono _ le_rfl le_rfl
      change 90*v.count ≤ 100*(v.count+1)+0
      omega
    · simpa only [part,q,time,Function.comp_apply,Option.map_some,Option.elim_some,
        Option.elim'_some,Nat.add_assoc] using
        field header xs (sel a).1 (sel a).2 (out a) (index a) moveRow env (child a) dr b hb
  have compiled := series_bounded_at part v q time _ _ env run l r base hr
  have hl : (none :: (steps.map sel).map some) = l.map (Option.map sel) := by
    simp [l,List.map_map,Function.comp_def]
  have main : routeCommand moveRow (steps.map sel) = seriesCommand part l := by
    rw [routeCommand,hl,series_map]
  have outcome : Task.forest q l = w := by
    simp only [l,Task.forest_cons,forest_map]
    rfl
  have clock : seriesClock v.count time l =
      (45*v.count+100*(v.count+1)+7)*(steps.length+1) + costSum t steps + 60*v.count+10 := by
    change (45*v.count+(100*(v.count+1)+0)+7) + costSum _ (steps.map some) + _ + _ = _
    simp only [costSum,List.map_map,time,Function.comp_def,Option.elim_some]
    have eq := route_sum (45*v.count+100*(v.count+1)+7) t steps
    simp only [costSum] at eq
    simp_rw [show ∀ a : K, 45*v.count+(100*(v.count+1)+t a)+7 =
      (45*v.count+100*(v.count+1)+7)+t a by intro; omega]
    rw [eq]
    ring
  rw [outcome,clock,← main] at compiled
  apply compiled.mono _ (by change _ ≤ base+170*(v.count+1)+w.count+S; omega)
    (by change _ ≤ 170*(v.count+1)+D; omega)
  change _ ≤ (steps.length+2)*(160*(v.count+1))+costSum t steps
  have mult := Nat.mul_le_mul_right (steps.length+1)
    (show 45*v.count+100*(v.count+1)+7 ≤ 160*(v.count+1) by omega)
  rw [show (steps.length+2)*(160*(v.count+1)) =
    (160*(v.count+1))*(steps.length+1)+160*(v.count+1) by ring]
  omega

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageMoves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked source indices and oriented chart slots in each sparse stage route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open Interchange Interchange.RectangleAtlas StageLedger StageRoute IntegerMultiplication.Port

variable {g : Frame} (r : Realization g)

theorem prepare_correct : r.CorrectRoute 0 (Sum.elim id Sigma.fst)
    (Sum.elim (fun _ => .idle) .prepare) := by
  rintro (v|e) <;> rfl

theorem align_correct : r.CorrectRoute 1 (Sum.map id Prod.snd)
    (Sum.elim (fun _ => .idle) (fun (j,e) => .align j e)) := by
  rintro (v|⟨j,e⟩) <;> rfl

theorem gather_correct : r.CorrectRoute 3
    (Sum.elim id (fun (j,t) => gatherFrom r.rect (r.sel true) j t))
    (Sum.elim (fun _ => .idle) (fun (j,t) => .gather j t)) := by
  rintro ((v|⟨j,b⟩)|⟨j,i,_|b⟩)
  · rfl
  · rfl
  · change (label (((minor g true)[i.val]?).getD 0),
      some (false,labelChart g false j.val (((minor g true)[i.val]?).getD 0))) = _
    rw [r.minor_get]; rfl
  · rfl

theorem distribute_correct : r.CorrectRoute 5
    (Sum.map id (fun (j,t) => (j,t.1)))
    (Sum.elim (fun _ => .idle) (fun (j,t) => .distribute j t)) := by
  rintro ((v|⟨j,b⟩)|⟨j,i,_|b⟩)
  · rfl
  · rfl
  · change (rankRow j.val i.val,
      some (true,labelChart g true j.val (((minor g false)[i.val]?).getD 0))) = _
    rw [r.minor_get]; rfl
  · rfl

theorem unalign_correct : r.CorrectRoute 7 (Sum.map id (fun (j,e) => (j,e.2.1)))
    (Sum.elim (fun _ => .idle) (fun (j,e) => .unalign j e)) := by
  rintro ((v|⟨j,i⟩)|⟨j,e⟩) <;> rfl

theorem restore_correct : r.CorrectRoute 9 id (Sum.elim (fun _ => .idle) .restore) := by
  rintro (v|e) <;> rfl

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal truth tables for an interchange bank instruction

The bank order, alphabet and table operation are inputs to the compiler. An
entry is a pair of raw P192 forests in the specified input and output orders.
The code reads the same literal table that is generated by enumerating all
input tuples. This includes nullary tables and empty output banks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem word_mem {A : Type*} (alphabet : List A) (w : List A) (h : ∀ a ∈ w, a ∈ alphabet) :
    w ∈ words alphabet w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,h _ List.mem_cons_self,
      List.mem_map.mpr ⟨w,ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),rfl⟩⟩

private theorem forest_inj {A : Type*} {enc : A → Tree} (h : Function.Injective enc) :
    Function.Injective (Task.forest enc) := by
  intro x
  induction x with
  | nil =>
    intro y e
    cases y with
    | nil => rfl
    | cons => contradiction
  | cons a w ih =>
    intro y e
    cases y with
    | nil => contradiction
    | cons b z =>
      exact congrArg₂ List.cons (h (Tree.fork.inj e).1) (ih (Tree.fork.inj e).2)

private theorem first_result {A : Type*} {enc : A → Tree} (h : Function.Injective enc)
    (out : List A → Tree) {w : List A} (t : List (List A)) (hw : w ∈ t) :
    RegisterLookup.read (t.map fun v => (Task.forest enc v,out v)) (Task.forest enc w) = out w := by
  induction t with
  | nil => cases hw
  | cons v t ih =>
    simp only [List.map_cons,RegisterLookup.read]
    by_cases he : v = w
    · simp [he]
    · rw [ite_eq_right ((forest_inj h).ne he)]
      exact ih ((List.mem_cons.mp hw).resolve_left (Ne.symm he))

theorem literal_correct {A : Type*} (alphabet : List A) (arity : ℕ) (enc : A → Tree)
    (henc : Function.Injective enc) (result : List A → Tree) (w : List A)
    (len : w.length = arity) (hw : ∀ a ∈ w, a ∈ alphabet) :
    RegisterLookup.read (literal alphabet arity enc result) (Task.forest enc w) = result w ∧
    (Task.forest enc w,result w) ∈ literal alphabet arity enc result := by
  have hm : w ∈ words alphabet arity := len ▸ word_mem alphabet w hw
  exact ⟨first_result henc result _ hm, List.mem_map.mpr ⟨w,hm,rfl⟩⟩

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating linear bank tables over a variable finite residue ring

The generator takes a modulus, an input arity and a matrix of natural numbers.
The resulting list of pairs is primitive recursive in all three arguments.
Physical letters are P192 tally trees; their entire truth table is generated from
the numerical matrix. Rectangular matrices and arity zero are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*} [Primcodable X]

theorem numeral_injective : Function.Injective numeral := by
  intro i j h
  have e := congrArg Tree.count h
  change size (tally i) = size (tally j) at e
  simpa [size_tally,tally] using e

private theorem dot_sum (c w : List ℕ) (n : ℕ) :
    dot c w n = ∑ i ∈ Finset.range n, c.getD i 0 * w.getD i 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp [dot, ih, Finset.sum_range_succ]

private theorem get_residues {p n : ℕ} (v : Fin n → ZMod p) (i : Fin n) :
    (residues v).getD i.val 0 = (v i).val := by
  simp [List.getD, residues]

theorem dot_mod {p n : ℕ} [NeZero p] (c w : Fin n → ZMod p) :
    dot (residues c) (residues w) n % p = (∑ i, c i * w i).val := by
  have hc : (dot (residues c) (residues w) n : ZMod p) = ∑ i, c i * w i := by
    rw [dot_sum, ← Fin.sum_univ_eq_sum_range]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [get_residues, get_residues, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hc

/-- The literal table used on tape realizes multiplication by the requested
matrix over the actual residue ring. -/
theorem matrixTable_correct {p m n : ℕ} [NeZero p]
    (M : Matrix (Fin m) (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    let t := matrixTable p n (List.ofFn fun i => residues (M i))
    let u := numeralWord (residues x)
    let v := numeralWord (residues (M.mulVec x))
    RegisterLookup.read t u = v ∧ (u,v) ∈ t := by
  have hw (a : ℕ) (h : a ∈ residues x) : a ∈ List.range p := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact List.mem_range.mpr (ZMod.val_lt _)
  have h := literal_correct (List.range p) n numeral numeral_injective
    (fun w => numeralWord ((List.ofFn fun i => residues (M i)).map fun c => dot c w n % p))
    (residues x) (by simp [residues]) hw
  simp only [List.map_ofFn,Function.comp_def,dot_mod] at h
  simpa only [matrixTable,matrixRows,List.map_map,literal,Function.comp_def,
    List.map_ofFn,residues,Matrix.mulVec,dotProduct,numeralWord] using h

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-preserving traversal of a P192 forest

Each application of the row command runs above the unconsumed input. The
traversal parks the resulting row on register one and restores it in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code
open CommonRegisters Space

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowBody)

private theorem row_fits {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k))
    (env : Env) (r : Deck) :
    Fits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (costSum t rows + 100 * (Task.forest q rows).count) := by
  let G := rowBody op :: env
  induction rows generalizing r with
  | nil =>
    exact (fits_bit (b := false) (c := give 0) (fits_give false ..)).mono (by simp [Tree.count])
  | cons x xs ih =>
    have head := hc x G (pile 0 (Task.forest p xs) r)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest p xs) r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at park
    have tail := (ih (pile 1 (q x) r)).again0
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at tail
    have restore := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest q xs) r)
    apply (fits_pair (head.join (park.join (tail.join (restore.join (fits_pack _ _ r 0 G)))))).mono
    simp only [costSum_cons, Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- The calls add their own clocks. Parking and rebuilding the forest costs
a linear function of the output volume. -/
theorem map_fits {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k))
    (env : Env) (r : Deck) :
    Fits env (mapCommand op) (pile 0 (Task.forest p rows) r) (pile 0 (Task.forest q rows) r)
      (costSum t rows + 100 * (Task.forest q rows).count + 10) :=
  (row_fits rows p q op t hc env r).tie.mono (by omega)


private theorem row_bounded {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (S : ℕ) (hc : ∀ k env r base, DeckCap base r →
      BoundedFits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k) (base + S) S)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let depth := mapSpace S (Task.forest p rows) (Task.forest q rows)
    BoundedFits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (costSum t rows + 100 * (Task.forest q rows).count)
      (base + depth) depth := by
  let G := rowBody op :: env
  induction rows generalizing r base with
  | nil =>
    let depth := mapSpace S (.atom false) (.atom false)
    have cap : DeckCap (base + depth) (pile 0 (.atom false) r) :=
      (hr.pile 0 _).mono (by simp [depth, mapSpace, Tree.count])
    have write := BoundedFits.give false r 0 G (depth := depth) cap
    exact (BoundedFits.bit (b := false) (c := give 0) write cap
      (by simp [depth, mapSpace, Tree.count])).mono (by simp [Tree.count]) le_rfl le_rfl
  | cons x xs ih =>
    let tailIn := Task.forest p xs
    let tailOut := Task.forest q xs
    let parentIn := Tree.fork (p x) tailIn
    let parentOut := Tree.fork (q x) tailOut
    let depth := mapSpace S parentIn parentOut
    let cap := base + depth
    have amount : depth = S + 50 * ((p x).count + tailIn.count + 1 +
        ((q x).count + tailOut.count + 1)) := rfl
    have one : 1 ≤ depth := by omega
    have room : depth - 1 + 1 ≤ depth := by omega
    have hi : DeckCap cap (pile 0 parentIn r) := (hr.pile 0 _).mono (by
      dsimp only [cap, parentIn, Tree.count]
      omega)
    have ho : DeckCap cap (pile 0 parentOut r) := (hr.pile 0 _).mono (by
      dsimp only [cap, parentOut, Tree.count]
      omega)
    have head := (hc x G (pile 0 tailIn r) _ (hr.pile 0 _)).mono le_rfl
      (show base + tailIn.count + S ≤ cap by dsimp only [cap]; omega)
      (show S ≤ depth - 1 by omega)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 tailIn r)
    have store := BoundedFits.of_fits park (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 tailIn).pile 0 (q x)) i; dsimp only [cap]; omega)
      (by omega)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at store
    have tail := (ih (pile 1 (q x) r) _ (hr.pile 1 _)).again0
    have tailCap : base + (q x).count + mapSpace S tailIn tailOut ≤ cap := by
      dsimp only [cap, mapSpace]; omega
    have tailDepth : mapSpace S tailIn tailOut ≤ depth - 1 := by
      dsimp only [mapSpace]; omega
    have remaining := tail.mono le_rfl tailCap tailDepth
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at remaining
    have restore := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 tailOut r)
    have back := BoundedFits.of_fits restore (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 tailOut).pile 1 (q x)) i; dsimp only [cap]; omega)
      (by omega)
    have pack := BoundedFits.pack (q x) tailOut r 0 G (depth := depth) ho
    have whole := head.join (store.join (remaining.join (back.join pack room) room) room) room
    apply (BoundedFits.pair whole hi one).mono _ le_rfl le_rfl
    simp only [costSum_cons, Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- Space for the forest and the largest row call suffices, even for a leaf
whose clock exceeds its space bound. -/
theorem map_bounded {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (S : ℕ) (hc : ∀ k env r base, DeckCap base r →
      BoundedFits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k) (base + S) S)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let depth := mapSpace S (Task.forest p rows) (Task.forest q rows)
    BoundedFits env (mapCommand op) (pile 0 (Task.forest p rows) r) (pile 0 (Task.forest q rows) r)
      (costSum t rows + 100 * (Task.forest q rows).count + 10) (base + depth) depth :=
  (row_bounded rows p q op t S hc env r base hr).tie.mono (by omega) le_rfl le_rfl


end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomTranspose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A three-register compiler for P192's narrow transpose

The finite number of fields determines the compiled sequence of scans. The
record dimension is a runtime input. The live data bound contains a single
input matrix, a single output matrix, and fixed multiples of one scan's
working volume. No charge for the number of scans enters the space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem sum_add {K : Type} (a b : K → ℕ) (l : List K) :
    costSum (fun k => a k + b k) l = costSum a l + costSum b l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [costSum_cons, ih]; omega

private theorem sum_const_p1 {K : Type} (a : ℕ) (l : List K) :
    costSum (fun _ => a) l = l.length * a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_swap {K A : Type} (f : A → K → ℕ) (rows : List A) (cols : List K) :
    costSum (fun a => costSum (f a) cols) rows =
      costSum (fun k => costSum (fun a => f a k) rows) cols := by
  induction rows with
  | nil => simp only [costSum_nil, sum_const_p1, Nat.mul_zero]
  | cons a rows ih =>
    simp only [costSum_cons]
    rw [sum_add, ih]

private theorem sum_forest {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :
    costSum (fun a => (Task.forest (v a) cols).count) rows =
      rows.length * (cols.length + 1) + costSum (fun a => costSum (fun k => (v a k).count) cols) rows := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [costSum_cons, costSum_cons, ih, List.length_cons, Nat.succ_mul, Task.forest_count]
    omega

/-- The only volume difference between a forest matrix and its transpose comes from
the two forest constructors per outer row. This also covers empty dimensions. -/
theorem forest_transpose_volume {K A : Type} (cols : List K) (rows : List A) (v : A → K → Tree) :
    (Task.forest (fun k => Task.forest (fun a => v a k) rows) cols).count + 2 * rows.length =
      (Task.forest (fun a => Task.forest (v a) cols) rows).count + 2 * cols.length := by
  rw [Task.forest_count, Task.forest_count]
  rw [sum_forest, sum_forest, sum_swap (fun k a => (v a k).count)]
  ring

theorem transpose_volume {K A : Type} (cols : Series K) (rows : Series A) (v : A → K → Tree) :
    (stripe cols (fun k => stripe rows (fun a => v a k))).count + 2 * rows.count =
      (stripe rows (stripe cols ∘ v)).count + 2 * cols.count := by
  simpa only [Function.comp_def, stripe_simple, Series.count] using
    forest_transpose_volume cols.explore rows.explore v

/-- A uniform narrow transpose for raw serialized P192 matrices. A pass
per output field keeps its clock linear for each fixed finite field layout.
All layouts use the same three data registers and the same space constants. -/
theorem transpose_bounded {K A : Type} [DecidableEq K] (cols : Series K) (rows : Series A)
    (v : A → K → Tree) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := stripe rows (stripe cols ∘ v)
    let dst := stripe cols (fun k => stripe rows (fun a => v a k))
    BoundedFits env (transposeCommand cols) (pile 0 src r) (pile 0 dst r)
      (250 * (cols.count + 1) * (src.count + 1))
      (base + 253 * src.count + 2 * cols.count + 10) (252 * src.count + 10) := by
  let src := stripe rows (stripe cols ∘ v)
  let dst := stripe cols (fun k => stripe rows (fun a => v a k))
  have volume := transpose_volume cols rows v
  change dst.count + _ = src.count + _ at volume
  have run := series_bounded (fun k => columnCommand (cols.explore.idxOf k)) src
    (fun k => stripe rows (fun a => v a k)) (fun _ => 191 * src.count) (192 * src.count)
    (fun k env r base h =>
      (column_bounded cols rows v k env r base h).mono le_rfl le_rfl (by dsimp [src]; omega))
    cols.explore env r base hr
  rw [← stripe_simple] at run
  apply run.mono
  · change seriesClock src.count (fun _ => 191 * src.count) cols.explore ≤
      250 * (cols.count + 1) * (src.count + 1)
    simp only [seriesClock, sum_const_p1, Series.count]
    ring_nf
    omega
  · change base + 60 * src.count + dst.count + 192 * src.count + 10 ≤
      base + 253 * src.count + 2 * cols.count + 10
    omega
  · change 60 * src.count + 192 * src.count + 10 ≤ 252 * src.count + 10
    omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource bounds for the P192 two-forest zipper

This is the command that P192 uses to pair records in tape order. The heads
of the two streams, a reusable transit register and a register holding
completed pairs suffice for every input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Code.Task
open CommonRegisters Space

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (zipBody)

/-- Both forests have one record for each entry of the same input list. -/
theorem zip_fits {X : Type*} (f g : X → Tree) (l : List X) (E : Env) (r : Deck) :
    Fits E zipCommand (pile 0 (.fork (forest f l) (forest g l)) r)
      (pile 0 (forest (fun x => .fork (f x) (g x)) l) r)
      (200 * ((forest f l).count + (forest g l).count + 1)) := by
  let j := fun x => Tree.fork (f x) (g x)
  let b := zipBody
  let H := fun l => 150 * ((forest f l).count + (forest g l).count)
  suffices hc : Fits (b::E) b (pile 1 (forest f l) (pile 0 (forest g l) r))
      (pile 0 (forest j l) r) (H l) by
    refine (fits_pair ((fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide)
      (forest f l) E _).join hc.tie)).mono ?_
    simp only [H]
    omega
  induction l generalizing r with
  | nil => exact (fits_bit (b:=false) (fits_bit (b:=false) (fits_give false r _ _))).mono (by simp [H])
  | cons x l ih =>
    let env := b::E
    let z := pile 1 (forest f l) (pile 0 (forest g l) r)
    have h₁ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (f x) env
      (pile 0 (g x) z)
    have h₂ := fits_pack (f x) (g x) z 0 env
    have h₃ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (j x) env z
    have hi := ih (pile 3 (j x) r)
    rw [pile_comm 0 _ r 3 _ (by decide), pile_comm 1 _ _ 3 _ (by decide),
        pile_comm 0 (forest j l) _ _ _ (by decide)] at hi
    have h₄ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (j x) env (pile 0 (forest j l) r)
    have he := h₁.join (h₂.join (h₃.join ((Fits.again0 hi).join (h₄.join (fits_pack _ _ _ _ _)))))
    dsimp only [z] at he
    rw [pile_comm 1 (f x) _ 0 (g x) (by decide),
        pile_comm 1 _ r 0 (forest g l) (by decide),
        pile_comm 1 _ _ 0 (forest g l) (by decide)] at he
    have he' := fits_pair (c := fun _ => .pass) he
    rw [pile_comm 0 (.fork ..) _ 1 _ (by decide),
        pile_comm 0 (.fork ..) r 1 _ (by decide)] at he'
    refine (fits_pair he').mono ?_
    simp only [H, Tree.count, j, forest_cons]
    omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse narrow transpose with four P192 data registers

The input is a forest of columns and a same-height column of empty rows.
The interpreter parks the first column, recursively transposes the remaining
columns, and zips the first column onto the resulting rows. The parked
columns are disjoint parts of the initial input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem empty_count {A : Type} (rows : List A) : (emptyRows rows).count = 2 * rows.length + 1 := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change 1 + (emptyRows rows).count + 1 = _
    rw [ih, List.length_cons]
    omega

private theorem row_bound {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :
    (rowForest v rows cols).count ≤ (blendInput v rows cols).count := by
  have eq := forest_transpose_volume cols rows v
  change (colForest v rows cols).count + _ = (rowForest v rows cols).count + _ at eq
  simp only [blendInput, Tree.count, empty_count]
  omega

private theorem blend_body_bounded {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := blendInput v rows cols
    BoundedFits (blendBody :: env) blendBody (pile 0 src r) (pile 0 (rowForest v rows cols) r)
      (400 * (cols.length + 1) * (src.count + 1)) (base + 300 * src.count) (300 * src.count) := by
  let G := blendBody :: env
  induction cols generalizing base r with
  | nil =>
    let src := blendInput v rows []
    have origin : DeckCap (base + 300 * src.count) (pile 0 src r) :=
      (hr.pile 0 src).mono (by omega)
    have ha : 1 ≤ 300 * src.count := by have := src.count_pos; omega
    have ret := BoundedFits.pass (env := G) (depth := 300 * src.count)
      ((hr.pile 0 (emptyRows rows)).mono (show base + (emptyRows rows).count ≤ base + 300 * src.count by
        change _ ≤ base + 300 * (1 + (emptyRows rows).count + 1)
        omega))
    apply (BoundedFits.pair (BoundedFits.bit (b := false) (c := fun _ => .pass) ret origin.exposeFork ha)
      origin ha).mono _ le_rfl le_rfl
    change _ ≤ 400 * (0 + 1) * (src.count + 1)
    omega
  | cons k cols ih =>
    let front := Task.forest (fun a => v a k) rows
    let left := colForest v rows cols
    let blanks := emptyRows rows
    let next := blendInput v rows cols
    let result := rowForest v rows cols
    let src := blendInput v rows (k :: cols)
    let cap := base + 300 * src.count
    let depth := 300 * src.count
    have sizes : src.count = front.count + next.count + 1 := by
      change (front.count + left.count + 1) + blanks.count + 1 =
        front.count + (left.count + blanks.count + 1) + 1
      omega
    have hn : next.count = left.count + blanks.count + 1 := rfl
    have small : result.count ≤ next.count := row_bound v rows cols
    have hd : 1 ≤ depth := by dsimp [depth]; omega
    have origin : DeckCap cap (pile 0 src r) := (hr.pile 0 src).mono (by dsimp [cap]; omega)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) front G
      (pile 0 left (pile 0 blanks r))
    have hp := BoundedFits.of_fits park (cap := cap) (depth := depth - 1)
      (fun i => by have := (((hr.pile 0 blanks).pile 0 left).pile 0 front) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    rw [pile_comm 1 front _ 0 left (by decide), pile_comm 1 front r 0 blanks (by decide)] at hp
    have mk := BoundedFits.pack left blanks (pile 1 front r) 0 G (depth := depth - 1)
      ((hr.pile 1 front |>.pile 0 next).mono (show base + front.count + next.count ≤ cap by
        dsimp [cap]; omega))
    have recurse := (ih (pile 1 front r) _ (hr.pile 1 front)).again0
    have call := recurse.mono le_rfl (show base + front.count + 300 * next.count ≤ cap by
      dsimp [cap]; omega) (show 300 * next.count ≤ depth - 1 by dsimp [depth]; omega)
    rw [pile_comm 0 result r 1 front (by decide)] at call
    have move := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) front G (pile 0 result r)
    have hb := BoundedFits.of_fits move (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 result).pile 1 front) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    let pair := Tree.fork front result
    have fused : pair.count = front.count + result.count + 1 := rfl
    have mk2 := BoundedFits.pack front result r 0 G (depth := depth - 1)
      ((hr.pile 0 pair).mono (show base + pair.count ≤ cap by dsimp [cap]; omega))
    have zip := zip_fits (fun a => v a k) (fun a => Task.forest (v a) cols) rows G r
    change Fits G zipCommand (pile 0 pair r) (pile 0 (rowForest v rows (k :: cols)) r)
      (200 * (front.count + result.count + 1)) at zip
    have joined := BoundedFits.of_fits zip (cap := cap) (depth := depth)
      (fun i => by have := hr.pile 0 pair i; dsimp [cap]; omega) (by dsimp [depth]; omega)
    have room : depth - 1 + 1 ≤ depth := by omega
    have stage := hp.join (mk.join (call.join (hb.join (mk2.join joined room) room) room) room) room
    apply (BoundedFits.pair (BoundedFits.pair stage origin.exposeFork hd) origin hd).mono _ le_rfl le_rfl
    have child := Nat.mul_le_mul_left (400 * (cols.length + 1)) (show next.count + 1 ≤ src.count + 1 by omega)
    change 42 * front.count + (1 + ((400 * (cols.length + 1) * (next.count + 1) + 1) +
      (42 * front.count + (1 + 200 * (front.count + result.count + 1) + 2) + 2) + 2) + 2) + 2 + 4 + 4 ≤
      400 * ((k :: cols).length + 1) * (src.count + 1)
    rw [List.length_cons, show 400 * (cols.length + 1 + 1) * (src.count + 1) =
      400 * (cols.length + 1) * (src.count + 1) + 400 * (src.count + 1) by ring]
    omega

/-- The inverse with its supplied column of empty rows uses linear space in
their combined encoded volume and requires one linear pass per column. -/
theorem blend_bounded {K A : Type} (cols : Series K) (rows : Series A) (v : A → K → Tree)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k)))
      (stripe rows (fun _ => .atom false))
    BoundedFits env blendCommand (pile 0 src r) (pile 0 (stripe rows (stripe cols ∘ v)) r)
      (401 * (cols.count + 1) * (src.count + 1))
      (base + 300 * src.count) (300 * src.count) := by
  have run := (blend_body_bounded v rows.explore cols.explore env r base hr).tie
  simp only [Function.comp_def, stripe_simple, Series.count]
  apply run.mono _ le_rfl le_rfl
  let V := (blendInput v rows.explore cols.explore).count
  change 400 * (cols.explore.length + 1) * (V + 1) + 1 ≤ 401 * (cols.explore.length + 1) * (V + 1)
  ring_nf
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled table calls on aligned column banks

A scaffold provides one empty leaf for each record. A nonempty input bank
supplies the same scaffold by erasing one of its columns. A record operation
then acts on the ordered tuple of input fields and produces its output tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem erase_fits (v : Tree) (env : Env) (r : Deck) :
    Fits env eraseCell (pile 0 v r) (pile 0 (.atom false) r) (17 * v.count + 3) :=
  (fits_discard 0 v env r).join (fits_give false ..)

private theorem erase_charge {A : Type} (v : A → Tree) (l : List A) :
    costSum (fun a => 17 * (v a).count + 3) l + 100 * (Task.forest (fun _ => .atom false) l).count + 10 ≤
      240 * (Task.forest v l).count := by
  induction l with
  | nil => exact (by decide : 0 + 100 * 1 + 10 ≤ 240 * 1)
  | cons a l ih =>
    simp only [Task.forest_cons, Tree.count, costSum_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Construct the row scaffold from one column, with all other columns restored. -/
theorem scaffold_fits {K A : Type} [DecidableEq K] (cols : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) :
    let bank := stripe cols (fun k => stripe rows (fun a => v a k))
    Fits env (scaffold (cols.explore.idxOf k)) (pile 0 bank r)
      (pile 0 (.fork bank (stripe rows (fun _ => .atom false))) r) (430 * bank.count + 10) := by
  let col k := stripe rows (fun a => v a k)
  let bank := stripe cols col
  let blank := stripe rows (fun _ => .atom false)
  have small : (col k).count ≤ bank.count := by
    rw [show bank = Task.forest col cols.explore from stripe_simple ..]
    exact count_le_forest col (cols.complete k)
  have cp := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide) (by decide) bank env r
  have sel := cell_fits col cols.explore _ k (List.getElem?_idxOf (cols.complete k)) env (pile 1 bank r)
  rw [← stripe_simple] at sel
  have er := map_fits rows.explore (fun a => v a k) (fun _ => .atom false) eraseCell
    (fun a => 17 * (v a k).count + 3) (fun a => erase_fits (v a k)) env (pile 1 bank r)
  have er' := er.mono (erase_charge (fun a => v a k) rows.explore)
  rw [← stripe_simple, ← stripe_simple] at er'
  change Fits _ _ _ (pile 0 blank (pile 1 bank r)) _ at er'
  rw [pile_comm 0 blank r 1 bank (by decide)] at er'
  have mv := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) bank env (pile 0 blank r)
  apply (cp.join (sel.join (er'.join (mv.join (fits_pack bank blank r 0 env))))).mono
  change 45 * bank.count + (90 * bank.count + (240 * (col k).count +
    (42 * bank.count + 1 + 2) + 2) + 2) + 2 ≤ 430 * bank.count + 10
  omega

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (row_bound)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (blendInput)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (colForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (emptyRows)

theorem alignedCore_bounded {K L A : Type} [DecidableEq L] (cols : Series K) (dst : Series L)
    (rows : Series A) (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (t : A → ℕ) (S : ℕ)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (t a) (base + S) S) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let p := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k))) (stripe rows (fun _ => .atom false))
    let out := stripe dst (fun l => stripe rows (fun a => w a l))
    let V := (stripe rows (stripe dst ∘ w)).count
    let D := alignSpace S dst.count p.count V
    BoundedFits env (alignedCore dst op) (pile 0 p r) (pile 0 out r)
      (alignClock cols.count dst.count p.count V (costSum t rows.explore)) (base + D) D := by
  let p := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k))) (stripe rows (fun _ => .atom false))
  let ri := stripe rows (stripe cols ∘ v)
  let ro := stripe rows (stripe dst ∘ w)
  let D := alignSpace S dst.count p.count ro.count
  have small : ri.count ≤ p.count := by
    simpa only [ri, p, stripe_simple, Function.comp_def, rowForest, blendInput, colForest, emptyRows] using row_bound v rows.explore cols.explore
  have b := (blend_bounded cols rows v env r base hr).mono le_rfl
    (show base + 300 * p.count ≤ base + D by dsimp only [D,alignSpace]; omega)
    (show 300 * p.count ≤ D - 1 by dsimp only [D,alignSpace]; omega)
  have m := map_bounded rows.explore (stripe cols ∘ v) (stripe dst ∘ w) op t S hc env r base hr
  dsimp only at m
  rw [← stripe_simple, ← stripe_simple] at m
  have m' := m.mono le_rfl (show base + mapSpace S ri ro ≤ base + D by dsimp only [D,alignSpace,mapSpace]; omega)
    (show mapSpace S ri ro ≤ D - 1 by dsimp only [D,alignSpace,mapSpace]; omega)
  have u := (transpose_bounded dst rows w env r base hr).mono le_rfl
    (show base + 253 * ro.count + 2 * dst.count + 10 ≤ base + D by dsimp only [D,alignSpace]; omega)
    (show 252 * ro.count + 10 ≤ D by dsimp only [D,alignSpace]; omega)
  have room : D - 1 + 1 ≤ D := by dsimp only [D,alignSpace]; omega
  apply (b.join (m'.join u room) room).mono _ le_rfl le_rfl
  dsimp only [alignClock]
  omega

/-- An ordinary nonempty column bank constructs the scaffold before the aligned call. -/
theorem aligned_bounded {K L A : Type} [DecidableEq K] [DecidableEq L] (cols : Series K) (dst : Series L)
    (rows : Series A) (k : K) (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (t : A → ℕ) (S : ℕ)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (t a) (base + S) S) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bank := stripe cols (fun k => stripe rows (fun a => v a k))
    let p := Tree.fork bank (stripe rows (fun _ => .atom false))
    let out := stripe dst (fun l => stripe rows (fun a => w a l))
    let V := (stripe rows (stripe dst ∘ w)).count
    let D := alignSpace S dst.count p.count V + 432 * bank.count + 12
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst op) (pile 0 bank r) (pile 0 out r)
      (430 * bank.count + 12 + alignClock cols.count dst.count p.count V (costSum t rows.explore))
      (base + D) D := by
  let bank := stripe cols (fun k => stripe rows (fun a => v a k))
  let p := Tree.fork bank (stripe rows (fun _ => .atom false))
  let V := (stripe rows (stripe dst ∘ w)).count
  let d := alignSpace S dst.count p.count V
  let D := d + 432 * bank.count + 12
  have sf := scaffold_fits cols rows v k env r
  have one := BoundedFits.of_fits sf (cap := base + D) (depth := D - 1)
    (fun i => by have b := hr.pile 0 bank i; change (letters (pile 0 bank r) i).length + (430 * bank.count + 10) ≤ _; dsimp only [D]; omega)
    (by change 430 * bank.count + 10 ≤ _; dsimp only [D]; omega)
  have run := (alignedCore_bounded cols dst rows v w op t S hc env r base hr).mono le_rfl
    (show base + d ≤ base + D by dsimp only [D]; omega) (show d ≤ D by dsimp only [D]; omega)
  apply (one.join run (by dsimp only [D]; omega)).mono _ le_rfl le_rfl
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAlignedCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear costs of aligned record calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space

private theorem stream_size {A : Type} (s : Series A) (v : A → Tree) (C W : ℕ)
    (hW : 1 ≤ W) (h : ∀ a, (v a).count ≤ C * W) :
    (stripe s v).count ≤ (C + 2) * (s.count * W + 1) := by
  apply (stripe_size s v _ h).trans
  have hm := Nat.mul_le_mul_left s.count hW
  simp only [Nat.mul_one] at hm
  nlinarith

private theorem bank_size {A : Type} (s : Series A) (v : A → Tree) (C W : ℕ)
    (hW : 1 ≤ W) (h : ∀ a, (v a).count ≤ C * W) :
    (stripe s v).count ≤ (s.count * (C + 1) + 1) * W := by
  apply (stripe_size s v _ h).trans
  have hm := Nat.mul_le_mul_left s.count hW
  simp only [Nat.mul_one] at hm
  nlinarith

private theorem sum_const_p0 {A : Type} (l : List A) (n : ℕ) : costSum (fun _ => n) l = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih => rw [costSum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem time_scaled (f o bank vin vout work X : ℕ) (h : 1 ≤ X)
    (hb : bank ≤ X) (hi : vin + 1 ≤ X) (ho : vout + 1 ≤ X) (hw : work ≤ X) :
    430 * bank + 12 + alignClock f o vin vout work ≤ (3000 + 401 * (f + 1) + 250 * (o + 1) + 2 * o) * X := by
  have hv : vout ≤ X := by omega
  have const (u : ℕ) : u ≤ u * X := Nat.le_mul_of_pos_right _ h
  calc
    _ ≤ 430 * X + 12 * X + (401 * (f + 1) * X + X + 100 * X +
          10 * X + 250 * (o + 1) * X + 4 * X) := by
      unfold alignClock
      gcongr
      all_goals first | assumption | apply const
    _ = (557 + 401 * (f + 1) + 250 * (o + 1)) * X := by ring
    _ ≤ _ := Nat.mul_le_mul_right X (by omega)

private theorem space_scaled (f o bank vin vout space X : ℕ) (h : 1 ≤ X)
    (hb : bank ≤ X) (hi : vin + 1 ≤ X) (ho : vout + 1 ≤ X) (hw : space ≤ X) :
    alignSpace space o vin vout + 432 * bank + 12 ≤ (3000 + 401 * (f + 1) + 250 * (o + 1) + 2 * o) * X := by
  have d := Nat.mul_le_mul_left (2 * o) h
  simp only [Nat.mul_one] at d
  simp only [alignSpace, Nat.add_mul]
  omega

/-- The clock and workspace both scale with total record volume. For an empty
stream, the bound is independent of the field width. -/
theorem aligned_linear {K L A : Type} [DecidableEq K] [DecidableEq L]
    (cols : Series K) (dst : Series L) (rows : Series A) (k : K)
    (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (C W : ℕ) (hW : 1 ≤ W)
    (hv : ∀ a j, (v a j).count ≤ C * W) (hw : ∀ a j, (w a j).count ≤ C * W)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (C * W) (base + C * W) (C * W))
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let D := alignedFactor cols.count dst.count C * (rows.count * W + 1)
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst op)
      (pile 0 (stripe cols (fun j => stripe rows (fun a => v a j))) r)
      (pile 0 (stripe dst (fun j => stripe rows (fun a => w a j))) r) D (base + D) D := by
  let V := rows.count * W + 1
  let B := volumeFactor cols.count dst.count C
  let X := (B + 1) * V
  let S := if rows.count = 0 then 0 else C * W
  let bank := stripe cols (fun j => stripe rows (fun a => v a j))
  let blank := stripe rows (fun _ => .atom false)
  let input := Tree.fork bank blank
  let output := stripe rows (stripe dst ∘ w)
  have child (a : A) (env r base) (h : DeckCap base r) := hc a env r base h
  have arg (a : A) : S = C * W := by
    have pos := List.length_pos_of_mem (rows.complete a)
    simp [S, Nat.ne_of_gt (show 0 < rows.count from pos)]
  have run := aligned_bounded cols dst rows k v w op (fun _ => C * W) S
    (fun a e d b hd => by simpa only [arg a] using child a e d b hd) env r base hr
  have hV : 1 ≤ V := by dsimp [V]; omega
  have cn := Nat.mul_le_mul_left rows.count hW
  simp only [Nat.mul_one] at cn
  have bankCap : bank.count ≤ (cols.count * (C + 3) + 1) * V :=
    bank_size _ _ (C + 2) V hV fun j => stream_size _ _ C W hW fun a => hv a j
  have blankCap := stripe_size rows (fun _ => .atom false) 1 (fun _ => le_refl 1)
  change blank.count ≤ rows.count * (1 + 1) + 1 at blankCap
  have pCap : input.count ≤ B * V := by
    have hb : cols.count * (C + 3) + 4 ≤ B := by dsimp [B,volumeFactor]; omega
    have hg := Nat.mul_le_mul_right V hb
    change bank.count + blank.count + 1 ≤ _
    rw [Nat.add_mul] at bankCap hg
    dsimp only [V] at bankCap hg ⊢
    omega
  have roCap : output.count ≤ B * V := by
    have hd := stream_size rows (stripe dst ∘ w) (dst.count * (C + 1) + 1) W hW
      (fun a => bank_size dst _ C W hW (hw a))
    apply hd.trans (Nat.mul_le_mul_right _ ?_)
    dsimp [B,volumeFactor]
    rw [show dst.count * (C + 2) = dst.count * (C + 1) + dst.count by ring]
    omega
  have sCap : S ≤ B * V := by
    by_cases h : rows.count = 0
    · simp [S,h]
    have hh := Nat.mul_le_mul_right W (show 1 ≤ rows.count by omega)
    simp only [Nat.one_mul] at hh
    have bC : C ≤ B := by dsimp [B, volumeFactor]; omega
    have hv' : W ≤ V := by dsimp [V]; omega
    simpa only [S, ite_eq_right h] using Nat.mul_le_mul bC hv'
  have tCap : costSum (fun _ : A => C * W) rows.explore ≤ B * V := by
    rw [sum_const_p0]
    change rows.count * (C * W) ≤ _
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul (by dsimp [B,volumeFactor]; omega) (by dsimp [V]; omega)
  have x_pos : 1 ≤ X := Nat.mul_pos (by omega : 0 < B + 1) hV
  have bound1 : B * V + 1 ≤ X := by dsimp only [X]; rw [Nat.add_mul]; omega
  have bankX : bank.count ≤ X := by
    change bank.count + blank.count + 1 ≤ _ at pCap
    omega
  have ipX : input.count + 1 ≤ X := by omega
  have opX : output.count + 1 ≤ X := by omega
  have tX : costSum (fun _ : A => C * W) rows.explore ≤ X := by omega
  have sX : S ≤ X := by omega
  have tim := time_scaled cols.count dst.count bank.count input.count output.count _ X x_pos bankX ipX opX tX
  have sp := space_scaled cols.count dst.count bank.count input.count output.count _ X x_pos bankX ipX opX sX
  have scale : alignedFactor cols.count dst.count C * V =
      (3000 + 401 * (cols.count + 1) + 250 * (dst.count + 1) + 2 * dst.count) * X := Nat.mul_assoc ..
  rw [← scale] at tim sp
  exact run.mono tim (Nat.add_le_add_left sp base) sp

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomPayload
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Literal P192 table programs for aligned records and their contiguous payloads

Both applications read the same serialized column bank as the interchange.
The inner application assembles the tuple at a payload address. The outer
one groups and restores corresponding record streams. The emitted program
and its integer resource factors are determined by its finite table, field
orders and the selected scaffold column.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space RegisterLookup

/-- The physical clock and space match record count times payload width. In
particular a zero record count never incurs a charge for absent payloads. -/
theorem packed_bounded {K L A : Type} {P : A → Type} [DecidableEq K] [DecidableEq L]
    (cols : Series K) (dst : Series L) (rows : Series A) (payload : (a : A) → Series (P a))
    (width : ℕ) (hw : ∀ a, (payload a).count ≤ width) (k : K)
    (v : (a : A) → P a → K → Tree) (w : (a : A) → P a → L → Tree) (op : Cmd) (C : ℕ)
    (hv : ∀ a j z, (v a j z).count ≤ C) (hout : ∀ a j z, (w a j z).count ≤ C)
    (hc : ∀ a j env r base, DeckCap base r → BoundedFits env op
      (pile 0 (stripe cols (v a j)) r) (pile 0 (stripe dst (w a j)) r) C (base + C) C)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let D := packedFactor cols.count dst.count C * (rows.count * (width + 1) + 1)
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst (alignedCommand (cols.explore.idxOf k) dst op))
      (pile 0 (stripe cols (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe dst (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  let G := alignedFactor cols.count dst.count C
  let F := G + C + 2
  have size {a : A} (f : P a → Tree) (hf : ∀ j, (f j).count ≤ C) :
      (stripe (payload a) f).count ≤ F * (width + 1) := by
    apply (stripe_size (payload a) f C hf).trans
    have := Nat.mul_le_mul_right (C + 1) (hw a)
    dsimp only [F]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
    nlinarith
  apply aligned_linear cols dst rows k _ _ (alignedCommand (cols.explore.idxOf k) dst op)
    F (width + 1) (by omega)
  · exact fun a j => size _ (fun u => hv a u j)
  · exact fun a j => size _ (fun u => hout a u j)
  · intro a e d b hd
    have h := aligned_linear cols dst (payload a) k (v a) (w a) op C 1 le_rfl
      (fun j z => by simpa using hv a j z) (fun j z => by simpa using hout a j z)
      (fun j e' d' b' h' => by simpa only [Nat.mul_one] using hc a j e' d' b' h') e d b hd
    dsimp only at h
    simp only [Nat.mul_one] at h
    have le : G * ((payload a).count + 1) ≤ F * (width + 1) :=
      Nat.mul_le_mul (by dsimp only [F]; omega) (by have := hw a; omega)
    exact h.mono le (Nat.add_le_add_left le _) le
  · exact hr

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

private theorem test_run (env : Env) (w : Word) (r : Reg Ltr) :
    ∃ t ≤ 8*w.length+1, Prog.Run env (testWord w) r t
      (mark r ((w.map symbol).isPrefixOf (r 0))) := by
  induction w generalizing r with
  | nil => exact ⟨1,by simp,.push⟩
  | cons a w ih =>
    let z := symbol a
    change ∃ t ≤ _, Prog.Run env (testStep z (testWord w)) _ t _
    by_cases e : (r 0).head? = some z
    · obtain ⟨tail,tail_eq⟩ := List.head?_eq_some_iff.mp e
      let rr := setTape r 0 tail
      obtain ⟨t,ht,h⟩ := ih rr
      let b := (w.map symbol).isPrefixOf tail
      change Prog.Run env (testWord w) rr t (mark rr b) at h
      have pop : Prog.Run env (.pop 0) r 1 rr := by
        simpa only [rr, tail_eq, List.tail_cons] using (Prog.Run.pop (Γ := env) (i := 0) (r := r))
      have push : Prog.Run env (.push 0 z) (mark rr b) 1 (mark r b) := by
        convert (Prog.Run.push (Γ := env) (i := 0) (x := z) (r := mark rr b)) using 1
        all_goals try with_reducible_and_instances rfl
        funext j
        by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp_all [mark,rr,setTape,b]
      have done := pop.join (h.join push)
      refine ⟨1+(1+1+1+(1+t+1+1)),by simp at ht ⊢; omega,?_⟩
      unfold testStep
      apply Prog.Run.look
      simpa [e,tail_eq,b,z, List.isPrefixOf] using done
    · have bad : ((a::w).map symbol).isPrefixOf (r 0) = false := by
        cases he : r 0 with
        | nil => rfl
        | cons v vs =>
          have hv : v ≠ symbol a := by simpa [he,z] using e
          simp [List.isPrefixOf,hv.symm]
      refine ⟨2,by simp; omega,?_⟩
      rw [bad]
      unfold testStep
      apply Prog.Run.look (n := 1)
      simpa [e,give,mark,setTape] using (Prog.Run.push (Γ := env) (i := 1) (x := Ltr.bit false) (r := r))

private theorem literal_run (env : Env) (w : Word) (r : Reg Ltr) :
    Prog.Run env (literal w) r (3*w.length+1) (setTape r 0 (w.map symbol ++ r 0)) := by
  induction w with
  | nil => simpa [literal,setTape] using (Prog.Run.pass (Γ := env) (r := r) (A := Ltr))
  | cons a w ih =>
    let rr := setTape r 0 (w.map symbol ++ r 0)
    have h := ih.join (Prog.Run.push (Γ := env) (i := 0) (x := symbol a) (r := rr))
    convert h using 1
    · rfl
    · rw [List.length_cons]; omega
    · simp [rr,setTape]

private theorem spell_unique (x y : Tree) (r s : List Ltr) (e : x.spell++r = y.spell++s) :
    x=y ∧ r=s := by
  induction x generalizing y r s with
  | atom b =>
    cases y <;> simp_all [Tree.spell]
  | fork x₁ x₂ h₁ h₂ =>
    cases y with
    | atom b => simp [Tree.spell] at e
    | fork y₁ y₂ =>
      simp only [Tree.spell,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
      obtain ⟨rfl,he⟩ := h₁ _ _ _ e
      obtain ⟨rfl,rfl⟩ := h₂ _ _ _ he
      exact ⟨rfl,rfl⟩

private theorem match_tree (u x : Tree) (rest : List Ltr) :
    u.spell.isPrefixOf (x.spell++rest) = decide (u=x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_iff_prefix,decide_eq_true_eq]
  exact ⟨fun ⟨t,ht⟩ => (spell_unique u x t rest ht).1,fun h => h ▸ ⟨rest,rfl⟩⟩

private theorem compare (env : Env) (u x : Tree) (r : Deck) :
    Fits env (testWord (u.spell.map ltr)) (pile 0 x r)
      (pile 1 (.atom (decide (u=x))) (pile 0 x r)) (8*u.count+1) := by
  obtain ⟨t,ht,h⟩ := test_run env (u.spell.map ltr) (letters (pile 0 x r))
  refine ⟨t,by simpa using ht,?_⟩
  simpa [letters_pile,mark,setTape,List.map_map,Function.comp_def,match_tree,Tree.spell] using h

private theorem write (env : Env) (v : Tree) (r : Deck) :
    Fits env (literal (v.spell.map ltr)) r (pile 0 v r) (3*v.count+1) := by
  refine ⟨3*v.count+1,le_rfl,?_⟩
  simpa [letters_pile,setTape,List.map_map,Function.comp_def] using
    literal_run env (v.spell.map ltr) (letters r)

/-- Every input, including one outside the finite table, preserves all parked data. -/
theorem run (t : List (Tree × Tree)) (x : Tree) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 (result t x) r) (cost t) := by
  induction t with
  | nil => exact Fits.pass _
  | cons v t ih =>
    rcases v with ⟨u,v⟩
    let choose (b : Bool) : Cmd := bif b then (Code.discard 0).join (literal (v.spell.map ltr))
      else command t
    change Fits env ((testWord (u.spell.map ltr)).join (splitRoot 1 choose .pass))
      (pile 0 x r) (pile 0 (if u=x then v else result t x) r)
      (50*(u.count+v.count+1)+cost t)
    have cmp := compare env u x r
    by_cases e : u=x
    · subst u
      have ok := (fits_discard 0 x env r).join (write env v r)
      have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := true)
        (show Fits env (choose true) _ _ _ from ok)
      simp only [decide_true] at cmp
      simp only [ite_true, if_true,eq_self] at *
      exact (cmp.join branch).mono (by omega)
    · have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := false)
        (show Fits env (choose false) _ _ _ from ih)
      simp only [decide_eq_false e] at cmp
      rw [ite_eq_right e]
      exact (cmp.join branch).mono (by omega)

/-- The contract for any key occurring in the table, using the same selection
convention as the single-register lookup. -/
theorem run_lookup (t : List (Tree × Tree)) (x y : Tree) (hmem : (x,y) ∈ t)
    (hread : RegisterLookup.read t x = y) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 y r) (cost t) := by
  have agrees : ∀ t : List (Tree × Tree), (x,y) ∈ t → result t x = RegisterLookup.read t x := by
    intro t
    induction t with
    | nil => simp
    | cons uv t ih =>
      rcases uv with ⟨u,v⟩
      intro h
      by_cases e : u=x
      · simp [e,result,RegisterLookup.read]
      · have tail : (x,y) ∈ t := (List.mem_cons.mp h).resolve_left (fun he => e (congrArg Prod.fst he).symm)
        simp [e,result,RegisterLookup.read,ih tail]
  simpa only [agrees t hmem,hread] using run t x env r

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomCostSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective resource coefficients for the packed literal-table instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (volumeFactor)

theorem wordClock_spelledTable (tab : List (Tree × Tree)) :
    wordClock (spelledTable tab) = RegisterTable.cost tab := by
  induction tab with
  | nil => rfl
  | cons uv tab ih =>
    simp only [wordClock, spelledTable, List.map_cons, List.foldr_cons, spelling,
      List.length_map, Tree.spell_length, RegisterTable.cost] at *
    rw [ih]

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSyntax
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable syntax of aligned columns and record operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip GeneratorSyntax

variable {X : Type} [Primcodable X]

private theorem index_range {K : Type} [DecidableEq K] (cols : Series K) :
    cols.explore.map (fun a => cols.explore.idxOf a) = List.range cols.count := by
  apply List.ext_getElem (by simp [Series.count])
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range, cols.nodup.idxOf_getElem]

/-- Every enumeration of the same width emits the identical rank sequence. -/
theorem transpose_eq_range {K : Type} [DecidableEq K] (cols : Series K) :
    transposeCommand cols = seriesCommand columnCommand (List.range cols.count) := by
  rw [← index_range cols, InterchangeROM.series_map]
  rfl

/-- A numeric width can replace an abstract output layout in the emitted command. -/
theorem aligned_eq_natural {L : Type} [DecidableEq L] (rank : ℕ) (cols : Series L) (op : Cmd) :
    alignedCommand rank cols op = alignedCommand rank (Series.natural cols.count) op := by
  simp only [alignedCommand, alignedCore, transpose_eq_range, Series.count_natural]

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (eraseCell)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomROM
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed arithmetic command generated from a literal table file -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space InterchangeROMTable GeneratorSyntax

private theorem rows_le_clock {x y : Tree} {tab : List (Tree × Tree)} (hm : (x,y) ∈ tab) :
    x.count + y.count + 1 ≤ RegisterTable.cost tab := by
  induction tab with
  | nil => contradiction
  | cons uv tab ih =>
    rcases uv with ⟨u,v⟩
    rw [RegisterTable.cost]
    rcases List.mem_cons.mp hm with h | h
    · cases h
      omega
    · have := ih h
      omega

/-- Actual execution and absolute register ceiling for the literal, effective
table reader, including all copies, cleanup, and both restores of column order. -/
theorem romLayout_bounded {K L A : Type} [DecidableEq K] [DecidableEq L] {P : A → Type}
    (src : Series K) (dst : Series L) (k : K)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : (a : A) → P a → K → Tree) (w : (a : A) → P a → L → Tree) (tab : List (Tree × Tree))
    (ht : ∀ a j, RegisterLookup.read tab (stripe src (v a j)) = stripe dst (w a j) ∧
      (stripe src (v a j), stripe dst (w a j)) ∈ tab)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bytes := spelledTable tab
    let D := romPayloadFactor src.count dst.count bytes * (rows.count * (width + 1) + 1)
    BoundedFits env (romPayload (src.explore.idxOf k) dst.count bytes)
      (pile 0 (stripe src (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe dst (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  have sz (a j) := rows_le_clock (ht a j).2
  have h (a j env r base) (hd : DeckCap base r) :
      BoundedFits env (RegisterTable.command tab) (pile 0 (stripe src (v a j)) r)
        (pile 0 (stripe dst (w a j)) r) (2 * RegisterTable.cost tab)
        (base + 2 * RegisterTable.cost tab) (2 * RegisterTable.cost tab) := by
    have one := RegisterTable.run_lookup tab _ _ (ht a j).2 (ht a j).1 env r
    have hsize := sz a j
    change (stripe src (v a j)).count + _ + 1 ≤ _ at hsize
    exact (BoundedFits.of_fits one (cap := base + 2 * RegisterTable.cost tab) (depth := 2 * RegisterTable.cost tab)
      (fun i => by have := hd.pile 0 (stripe src (v a j)) i; change (letters (pile 0 (stripe src (v a j)) r) i).length + _ ≤ _; omega)
      (by omega)).mono (by omega) le_rfl le_rfl
  have call := packed_bounded src dst rows payload width hw k v w (RegisterTable.command tab)
    (2 * RegisterTable.cost tab)
    (fun a j z => by
      have sf := count_le_forest (v a j) (src.complete z)
      rw [← stripe_simple] at sf
      have u := sz a j
      change (stripe src (v a j)).count + _ + 1 ≤ _ at u
      omega)
    (fun a j z => by
      have sf := count_le_forest (w a j) (dst.complete z)
      rw [← stripe_simple] at sf
      have u := sz a j
      change _ + (stripe dst (w a j)).count + 1 ≤ _ at u
      omega)
    h env r base hr
  dsimp only at call ⊢
  let rank := src.explore.idxOf k
  rw [aligned_eq_natural rank dst (RegisterTable.command tab),
    aligned_eq_natural rank dst (alignedCommand rank (Series.natural dst.count) (RegisterTable.command tab))] at call
  have eqleaf : RegisterTable.build (spelledTable tab) = RegisterTable.command tab := rfl
  rw [romPayloadFactor, wordClock_spelledTable]
  unfold romPayload
  rw [eqleaf]
  exact call

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of every native rectangle register -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication.Strip

variable {g : Frame} (r : Realization g)

theorem order_tab (n : ℕ) : (r.order n).tab (r.code n) = bank g n := by
  have h (i : Fin (bank g n).length) :
      r.code n ((r.indexEquiv n).symm i) = (bank g n).get i := by
    have eq := r.physRank_get n ((r.indexEquiv n).symm i)
    change (bank g n).get (r.indexEquiv n ((r.indexEquiv n).symm i)) = _ at eq
    rw [Equiv.apply_symm_apply] at eq
    exact eq.symm
  change ((List.finRange _).map (r.indexEquiv n).symm).map (r.code n) = _
  rw [List.map_map]
  exact (List.map_congr_left (fun i _ => h i)).trans (List.map_get_finRange _)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the packed ground components of an interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem length_blocks {A : Type} (roles : List Role) (d : ℕ) (x : Role → ℕ → A) :
    (blocks roles d x).length = roles.length*d := by
  induction roles with
  | nil => simp [blocks]
  | cons a l ih =>
    change (((List.range d).map _ ) ++ blocks l d x).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem blocks_get {A : Type} (roles : List Role) (d : ℕ) (x : Role → ℕ → A)
    (v : Role) (hv : v ∈ roles) (j : ℕ) (hj : j < d) :
    (blocks roles d x)[roles.idxOf v*d+j]? = some (x v j) := by
  induction roles with
  | nil => cases hv
  | cons a l ih =>
    change (((List.range d).map (x a)) ++ blocks l d x)[(a::l).idxOf v*d+j]? = _
    by_cases e : a = v
    · subst a
      simp [List.getElem?_append_left (show j < ((List.range d).map (x v)).length by simpa),
        List.getElem?_eq_getElem (show j < ((List.range d).map (x v)).length by simpa)]
    · have hh : v ∈ l := (List.mem_cons.mp hv).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne _ e,Nat.succ_mul,List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map,List.length_range]
      convert ih hh using 2
      all_goals try with_reducible_and_instances rfl
      omega

theorem source_blocks (roles : List Role) (d : ℕ) (x : Role → ℕ → Tree)
    (v : Role) (hv : v ∈ roles) (j : ℕ) (hj : j < d) :
    InterchangeROM.source (blocks roles d x) (roles.idxOf v*d+j) = x v j := by
  simp [InterchangeROM.source,blocks_get roles d x v hv j hj]

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageExecute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the numbered sparse movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM CommonRegisters Space

variable {g : Frame} (r : Realization g)

private theorem rangeMap {A : Type} (d : ℕ) (f : ℕ → A) :
    (List.finRange d).map (fun i => f i.val) = (List.range d).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem cells_map {A : Type} (n d : ℕ) (x : Role → ℕ → A) :
    (r.cells n d).map (fun z => x (r.code n z.1) z.2.val) = blocks (bank g n) d x := by
  rw [← r.order_tab n]
  simp only [Series.tab,blocks,cells,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  exact rangeMap _ _

theorem length_cells (n d : ℕ) : (r.cells n d).length = (bank g n).length*d := by
  simpa only [List.length_map,length_blocks] using
    congrArg List.length (r.cells_map n d (fun _ _ => ()))

/-- The real, fixed-register collection of one movement instruction per ground
row. Each child clock in the finite ledger enters with coefficient one. -/
theorem execute_route {n d : ℕ} {src : r.Boundary (n+1) → r.Boundary n}
    {mv : r.Boundary (n+1) → r.NativeMove} (ok : r.CorrectRoute n src mv)
    (impl : Frame.Move → Cmd) (hdr : Tree) (x y : Role → ℕ → Tree)
    (time : r.Boundary (n+1) × Fin d → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ (b : r.Boundary (n+1)) (k : Fin d) rest base, DeckCap base rest →
      BoundedFits env (impl (r.operand (mv b))) (pile 0 (.fork hdr (x (r.code n (src b)) k.val)) rest)
        (pile 0 (y (r.code (n+1) b) k.val) rest) (time (b,k)) (base+S) D)
    (rest : Deck) (base : ℕ) (hbase : DeckCap base rest) :
    let v := packet hdr (blocks (bank g n) d x)
    let w := packet hdr (blocks (bank g (n+1)) d y)
    BoundedFits env (routeCommand impl (route g d n)) (pile 0 v rest) (pile 0 w rest)
      (((bank g (n+1)).length*d+2)*(160*(v.count+1)) + costSum time (r.cells (n+1) d))
      (base+170*(v.count+1)+w.count+S) (170*(v.count+1)+D) := by
  let roles := bank g n
  let xs := blocks roles d x
  let out := fun z : r.Boundary (n+1) × Fin d => y (r.code (n+1) z.1) z.2.val
  let sel := fun z : r.Boundary (n+1) × Fin d =>
    (roles.idxOf (r.code n (src z.1))*d+z.2.val,r.operand (mv z.1))
  have move : ∀ (z : r.Boundary (n+1) × Fin d) rr b, DeckCap b rr →
      BoundedFits env (impl (sel z).2) (pile 0 (.fork hdr (InterchangeROM.source xs (sel z).1)) rr)
        (pile 0 (out z) rr) (time z) (b+S) D := by
    rintro ⟨a,k⟩ rr b h
    simpa only [xs,roles,sel,out,source_blocks _ _ _ _ (r.code_mem n (src a)) _ k.isLt]
      using child a k rr b h
  have ix (z : r.Boundary (n+1) × Fin d) : (sel z).1 < xs.length := by
    change roles.idxOf (r.code n (src z.1))*d+z.2.val < (blocks roles d x).length
    rw [length_blocks]
    have lt := r.physRank_lt n (src z.1)
    have b := Nat.mul_le_mul_right d (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at b
    have hd := z.2.isLt
    dsimp only [roles]
    omega
  have run := route_bounded hdr xs (r.cells (n+1) d) sel impl out time S D env ix move rest base hbase
  have compiled : (r.cells (n+1) d).map sel = route g d n := by
    let key := fun v k => ((bank g n).idxOf (leg g n v).1*d+k,(leg g n v).2)
    have result := r.cells_map (n+1) d key
    have eq (z : r.Boundary (n+1) × Fin d) : key (r.code (n+1) z.1) z.2.val = sel z := by
      simp only [key,sel,roles,ok z.1]
    simp only [eq] at result
    apply result.trans
    apply List.flatMap_congr
    intro v _
    simp only [key]
  have output := congrArg (Task.forest id) (r.cells_map (n+1) d y)
  rw [Task.forest_map] at output
  change Task.forest out (r.cells (n+1) d) = _ at output
  rw [compiled,output,r.length_cells] at run
  exact run

end InterchangeROMStage.Frame.Realization

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code Space InterchangeROM

/-- A list of raw operators is executable on a specified trajectory of packed
states. Only one extra return slot is used, independently of list length. -/
theorem execute_trace {T M : Type} (tab : T → Cmd) (op : M → Cmd) (env : Env)
    (state : ℕ → Tree) (time : ℕ → ℕ) (cap depth : ℕ) (ops : List (Instruction T M)) (start : ℕ)
    (last : (state (start+ops.length)).count ≤ cap)
    (step : ∀ i (hi : i < ops.length) r base, DeckCap base r →
      BoundedFits env (instruction tab op ops[i]) (pile 0 (state (start+i)) r)
        (pile 0 (state (start+i+1)) r) (time (start+i)) (base+cap) depth)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (program tab op ops) (pile 0 (state start) r) (pile 0 (state (start+ops.length)) r)
      (traceClock time start ops.length) (base+cap) (depth+1) := by
  induction ops generalizing start with
  | nil =>
    exact BoundedFits.pass (fun j => by
      have hj := hr.pile 0 (state start) j
      simp only [List.length_nil,Nat.add_zero] at last ⊢
      omega)
  | cons a ops ih =>
    have first := step 0 (by simp) r base hr
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have hend : start+1+ops.length = start+(a::ops).length := by simp; omega
    have tail := ih (start+1) (by rw [hend]; exact last) (by
      intro i hi d b hd
      rw [show start+1+i = start+(i+1) by omega]
      exact step (i+1) (by simpa) d b hd)
    rw [hend] at tail
    exact first.join tail (by omega)

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Adopt.tab_one _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix table rows in native interchange serialization order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {K L : Type} {p : ℕ}

private theorem tab_ofFn {A B : Type} (s : Series A) (f : A → B) :
    List.ofFn (fun i => f (s.follow i)) = s.tab f := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp [Series.tab,Series.follow]
  rfl

private theorem ordered_mulVec [Fintype K] (input : Series K) (output : Series L)
    (M : Matrix L K (ZMod p)) (x : K → ZMod p) (i : Fin output.count) :
    Matrix.mulVec (fun i j => M (output.follow i) (input.follow j)) (x ∘ input.follow) i =
      M.mulVec x (output.follow i) := by
  change (∑ j, M (output.follow i) (input.follow j) * x (input.follow j)) =
    ∑ j, M (output.follow i) j * x j
  exact input.index.symm.sum_comp (fun j => M (output.follow i) j * x j)

/-- A generated numeric matrix table acts on the native P192 stripe for each
enumerated ground ring row, including non-canonical row orders. -/
theorem ordered_correct [NeZero p] [Fintype K] (input : Series K) (output : Series L)
    (M : Matrix L K (ZMod p)) (x : K → ZMod p) :
    let t := matrixTable p input.count (orderedCoefficients input output M)
    let u := stripe input (fun j => numeral (x j).val)
    let v := stripe output (fun i => numeral (M.mulVec x i).val)
    RegisterLookup.read t u = v ∧ (u,v) ∈ t := by
  let M' : Matrix (Fin output.count) (Fin input.count) (ZMod p) :=
    fun i j => M (output.follow i) (input.follow j)
  have H := matrixTable_correct M' (x ∘ input.follow)
  have em : (List.ofFn fun i => residues (M' i)) = orderedCoefficients input output M := by
    calc
      _ = List.ofFn (fun i => input.tab (fun j => (M (output.follow i) j).val)) :=
        congrArg (fun f => List.ofFn f) (funext fun i => tab_ofFn input (fun j => (M (output.follow i) j).val))
      _ = _ := tab_ofFn output (fun i => input.tab fun j => (M i j).val)
  have word {S : Type} (order : Series S) (v : S → ZMod p) :
      numeralWord (residues (v ∘ order.follow)) = stripe order (fun j => numeral (v j).val) := by
    simp only [numeralWord,residues,Function.comp_apply]
    rw [tab_ofFn order (fun j => (v j).val)]
    simp only [Series.tab,Task.forest_map,stripe_simple]
  have ei := word input x
  have hfun : M'.mulVec (x ∘ input.follow) = (M.mulVec x) ∘ output.follow :=
    funext (ordered_mulVec input output M x)
  have eo := word output (M.mulVec x)
  rw [← hfun] at eo
  dsimp only at H
  rw [em,ei,eo] at H
  exact H

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_across _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_append _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_cons _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_ite _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural-number matrices for the five grouped interchange gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

theorem coefficient_mulVec {A : Type} [Fintype A] (p : ℕ)
    (source : A → Ground) (hs : Function.Injective source) (ts : List Term)
    (covered : ∀ t ∈ ts, ∃ a, source a = t.1) (x : Ground → ZMod p) :
    ∑ a, (coefficient ts (source a) : ZMod p) * x (source a) = value x ts := by
  induction ts with
  | nil => simp [coefficient,value]
  | cons t rest ih =>
    obtain ⟨a,ha⟩ := covered t List.mem_cons_self
    have e (i : A) : t.1 = source i ↔ a = i := ha ▸ hs.eq_iff
    simp only [coefficient,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [show (∑ b, (((if t.1 = source b then t.2 else 0 : ℕ) : ℕ) : ZMod p) * x (source b)) =
      (t.2 : ZMod p) * x t.1 by
        rw [Fintype.sum_eq_single a (fun b hb => by simp [(e b).not.mpr (Ne.symm hb)])]
        simp [ha]]
    exact congrArg ((t.2 : ZMod p) * x t.1 + ·) (ih fun u hu => covered u (List.mem_cons_of_mem _ hu))

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableMatrix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.indexEquiv_val _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_across _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_append _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_cons _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_ite _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.value_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical rectangle matrices in the numbered stage banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

/-- The generated natural matrix uses canonical residue representatives in the
actual input and output serialization orders. -/
theorem gateMatrix_ordered {A B : Type} (c : Parameters) (t : Frame.Table)
    (inp : Series A) (out : Series B) (u : A → Ground) (v : B → Ground)
    (hi : expandRoles t.2.1 c.2.2.1 = inp.tab u) (ho : expandRoles t.2.2 c.2.2.1 = out.tab v) :
    gateMatrix c t = orderedCoefficients inp out (fun b a =>
      (coefficient (terms (decode c) t.1 (v b)) (u a) : ZMod c.2.1)) := by
  simp [gateMatrix,normalize,matrix,hi,ho,orderedCoefficients,Series.tab,List.map_map,
    Function.comp_def,ZMod.val_natCast]

/-- The finite physical lookup consumes the forest of ground letters and
produces the new forest. -/
theorem gate_lookup {A B : Type} [Fintype A] (c : Parameters) [NeZero c.2.1]
    (t : Frame.Table) (inp : Series A) (out : Series B) (u : A → Ground) (v : B → Ground)
    (hi : expandRoles t.2.1 c.2.2.1 = inp.tab u) (ho : expandRoles t.2.2 c.2.2.1 = out.tab v)
    (inj : Function.Injective u) (covered : ∀ b term, term ∈ terms (decode c) t.1 (v b) →
      ∃ a, u a = term.1) (x : Ground → ZMod c.2.1) :
    let table := matrixTable c.2.1 inp.count (gateMatrix c t)
    let src := stripe inp (fun a => numeral (x (u a)).val)
    let dst := stripe out (fun b => numeral (value x (terms (decode c) t.1 (v b))).val)
    RegisterLookup.read table src = dst ∧ (src,dst) ∈ table := by
  let M : Matrix B A (ZMod c.2.1) := fun b a => coefficient (terms (decode c) t.1 (v b)) (u a)
  have e : M.mulVec (x ∘ u) = fun b => value x (terms (decode c) t.1 (v b)) :=
    funext fun b => coefficient_mulVec _ u inj _ (covered b) x
  have h := ordered_correct inp out M (x ∘ u)
  dsimp only at h ⊢
  rw [e] at h
  rw [gateMatrix_ordered c t inp out u v hi ho]
  exact h

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCorrect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_align _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_idle _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_unalign _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the natural rectangle-gate matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open Interchange StageLedger StageRoute

variable {p : ℕ}

variable (g : Data)

variable {g} {r : B g → Rectangle (L g)} {I J : H g → L g}

private theorem sum_mem {A : Type} [Fintype A] (u : Finset A) (f : A → ZMod p) [DecidableEq A] :
    (∑ a, if a ∈ u then f a else 0) = ∑ a : u, f a.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f

theorem partial_correct (ok : FrameOK g r I J) (x : Ground → ZMod p)
    (o : L g ⊕ (Q g × B g)) (d : ℕ) :
    value x (partials g (Sum.elim native rRole o) d) =
      partialTable r (fun a => x (Sum.elim native qeRole a,d)) o := by
  rcases o with v | ⟨j,b⟩
  · simp [partials,native,plain,partialTable]
  · simp only [partials,rRole,rect,OfNat.ofNat_ne_zero,ite_false, if_false,value_across,
      ok.src,decide_eq_true_eq,value_ite,value_cons,value_nil,Nat.cast_one,one_mul,add_zero,
      partialTable,Sum.elim_inr,qeRole]
    exact sum_mem ((r b).sources) (fun v => x (active j v b,d))

theorem finish_correct (ok : FrameOK g r I J) (x : Ground → ZMod p) (v : L g) (d : ℕ) :
    value x (finish g (native v) d) =
      finishTable r (fun a => x (Sum.elim native eRole a,d)) v := by
  simp only [finish,native,plain,finishTable,eRole,Sum.elim_inl,Sum.elim_inr,value_across,
    value_cons,value_nil,value_ite,Nat.cast_one,one_mul,add_zero,ok.dst,decide_eq_true_eq]
  apply congrArg (x (native v,d) + ·)
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun b : B g => x (reserve v b,d))

theorem mix_correct [Fact p.Prime] (ok : FrameOK g r I J) (x : Ground → ZMod p)
    (o : (L g ⊕ (Q g × B g)) ⊕ (Q g × H g)) (d : ℕ) :
    value x (mix g (Sum.elim (Sum.elim native rRole) mRole o) d) =
      mixTable r I (fun i k : H g => (g.minor i k : ZMod p))
        (fun a => x (Sum.elim (Sum.elim native rRole) tRole a,d)) o := by
  rcases o with (v | ⟨j,b⟩) | ⟨j,i⟩
  · simp [mix,native,plain,mixTable]
  · simp [mix,rRole,rect,mixTable]
  · simp only [mix,mRole,mixed,Sum.elim_inr,ite_true, if_true,value_across,value_cons,value_nil,
      value_ite,add_zero,ok.row,ok.dst,decide_eq_true_eq,mixTable,applyRows,smul_eq_mul,tRole,
      Option.elim_none,Option.elim_some,mul_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg ((g.minor i k : ZMod p) * x (rankTerm j k 0,d) + ·)
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) (fun b : B g =>
      (g.minor i k : ZMod p) * x (rankTerm j k (b.1+1),d))

theorem scatter_correct [NeZero p] (hp : g.p = p) (ok : FrameOK g r I J) (x : Ground → ZMod p)
    (o : (L g ⊕ (Q g × L g)) ⊕ (Q g × B g)) (d : ℕ) :
    value x (scatter g (Sum.elim (Sum.elim native lRole) rRole o) d) =
      scatterTable r J (fun a => x (Sum.elim (Sum.elim native rRole) tRole a,d)) o := by
  rcases o with (v | ⟨j,v⟩) | ⟨j,b⟩
  · simp [scatter,native,plain,scatterTable]
  · simp [scatter,lRole,label,scatterTable,ok.col,tRole,Fin.val_inj]
  · have neg : ((g.p-1 : ℕ) : ZMod p) = -1 := by rw [hp,Nat.cast_pred (NeZero.pos p),ZMod.natCast_self,zero_sub]
    simp [rRole,rect,scatter,neg,ok.col,ok.src,scatterTable,tRole,sub_eq_add_neg,add_comm]

theorem collect_correct [Fact p.Prime] (x : Ground → ZMod p) (o : L g ⊕ Endpoint r true) (d : D g) :
    value x (collect g (Sum.elim native eRole o) d) =
      sumQueries r
        (InterchangeROMRepair.mixerMap (fun i k : D g => (g.base i k : ZMod p)))
        (fun j : Q g => InterchangeROMRepair.mixerMap (fun i k : D g => (g.query j i k : ZMod p)))
        (fun a (k : D g) => x (Sum.elim (Sum.elim native lRole) qeRole a,k)) o d := by
  rcases o with v | ⟨v,b⟩
  · simp [collect,native,plain,sumQueries,lRole,InterchangeROMRepair.mixerMap,Matrix.mulVec,dotProduct,
      Pi.add_apply,Finset.sum_apply]
  · simp [collect,eRole,reserve,sumQueries,qeRole,InterchangeROMRepair.mixerMap,Matrix.mulVec,dotProduct,
      Finset.sum_apply]

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCoverage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source-row coverage of the five rectangle tables

Every emitted coefficient has an input register in the typed bank of its gate.
The lane also lies in the ground field's fixed lane range. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

open Interchange StageLedger

namespace Covers

variable {A : Type} {src : A → Role} {n : ℕ}

theorem nil : Covers src n [] := by simp [Covers]

theorem single (a : A) (d : Fin n) (c : ℕ) : Covers src n [term (src a) d c] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨(a,d),rfl⟩

theorem cons (a : A) (d : Fin n) (c : ℕ) {ts : List Term} (h : Covers src n ts) :
    Covers src n (term (src a) d c :: ts) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨(a,d),rfl⟩
  · exact h t ht

theorem append {ts us} (h : Covers src n ts) (k : Covers src n us) : Covers src n (ts ++ us) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (k t)

theorem across {v : ℕ} {f : ℕ → List Term} (h : ∀ i : Fin v, Covers src n (f i)) :
    Covers src n (InterchangeROMStageTable.across v f) := by
  intro t ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  exact h ⟨i,List.mem_range.mp hi⟩ t ht

end Covers

variable {g : Data} {r : B g → Rectangle (L g)} {I J : H g → L g}

/-- The partial sum reads each occupied source of its rectangle. -/
theorem partial_covered (ok : FrameOK g r I J) (o : L g ⊕ (Q g × B g)) (d : D g) :
    Covers (Sum.elim (native (g:=g)) (qeRole (r:=r) (side:=false))) g.lanes
      (partials g (Sum.elim native rRole o) d) := by
  let src := (Sum.elim (native (g:=g)) (qeRole (r:=r) (side:=false)))
  change Covers src _ _
  rcases o with v | ⟨j,b⟩
  · exact Covers.single (src:=src) (.inl v) d 1
  · apply Covers.across
    intro v
    change Covers src _ (if g.src b v then _ else [])
    simp only [ok.src,decide_eq_true_eq]
    split
    next h => exact Covers.single (src:=src) (.inr (j,⟨v,b,h⟩)) d 1
    next => exact Covers.nil

/-- The inverse minor reads the singleton and each occupied destination rank term. -/
theorem mix_covered (ok : FrameOK g r I J)
    (o : (L g ⊕ (Q g × B g)) ⊕ (Q g × H g)) (d : D g) :
    Covers (Sum.elim (Sum.elim (native (g:=g)) (rRole (g:=g))) (tRole (r:=r) (s:=I) (side:=true))) g.lanes
      (mix g (Sum.elim (Sum.elim native rRole) mRole o) d) := by
  let src := (Sum.elim (Sum.elim (native (g:=g)) (rRole (g:=g))) (tRole (r:=r) (s:=I) (side:=true)))
  change Covers src _ _
  rcases o with (v | ⟨j,b⟩) | ⟨j,i⟩
  · exact Covers.single (src:=src) (.inl (.inl v)) d 1
  · exact Covers.single (src:=src) (.inl (.inr (j,b))) d 1
  · apply Covers.across
    intro k
    apply Covers.cons (src:=src) (.inr (j,⟨k,none⟩)) d
    apply Covers.across
    intro b
    simp only [ok.row,ok.dst,decide_eq_true_eq]
    split
    next h => exact Covers.single (src:=src) (.inr (j,⟨k,some ⟨b,h⟩⟩)) d _
    next => exact Covers.nil

/-- Scatter reads one retained rectangle and a source-incident rank term. -/
theorem scatter_covered (ok : FrameOK g r I J)
    (o : (L g ⊕ (Q g × L g)) ⊕ (Q g × B g)) (d : D g) :
    Covers (Sum.elim (Sum.elim (native (g:=g)) (rRole (g:=g))) (tRole (r:=r) (s:=J) (side:=false))) g.lanes
      (scatter g (Sum.elim (Sum.elim native lRole) rRole o) d) := by
  let src := (Sum.elim (Sum.elim (native (g:=g)) (rRole (g:=g))) (tRole (r:=r) (s:=J) (side:=false)))
  change Covers src _ _
  rcases o with (v | ⟨j,v⟩) | ⟨j,b⟩
  · exact Covers.single (src:=src) (.inl (.inl v)) d 1
  · apply Covers.across
    intro k
    split
    next => exact Covers.single (src:=src) (.inr (j,⟨k,none⟩)) d 1
    next => exact Covers.nil
  · apply Covers.cons (src:=src) (.inl (.inr (j,b))) d
    apply Covers.across
    intro k
    change Covers src _ (if g.src b (g.col k) then _ else [])
    simp only [ok.col,ok.src,decide_eq_true_eq]
    split
    next h => exact Covers.single (src:=src) (.inr (j,⟨k,some ⟨b,h⟩⟩)) d 1
    next => exact Covers.nil

/-- Each packed lane of each restored query is present in the collection bank. -/
theorem collect_covered (o : L g ⊕ Endpoint r true) (d : D g) :
    Covers (Sum.elim (Sum.elim (native (g:=g)) (lRole (g:=g))) (qeRole (r:=r) (side:=true))) g.lanes
      (collect g (Sum.elim native eRole o) d) := by
  let src := (Sum.elim (Sum.elim (native (g:=g)) (lRole (g:=g))) (qeRole (r:=r) (side:=true)))
  change Covers src _ _
  rcases o with v | ⟨v,b⟩
  · change Covers src _ (_ ++ _)
    apply Covers.append
    · apply Covers.across
      intro k
      exact Covers.single (src:=src) (.inl (.inl v)) k _
    · apply Covers.across
      intro j
      apply Covers.across
      intro k
      exact Covers.single (src:=src) (.inl (.inr (j,v))) k _
  · apply Covers.across
    intro j
    apply Covers.across
    intro k
    exact Covers.single (src:=src) (.inr (j,⟨v,b⟩)) k _

/-- The final gate adds only destination-incident restored rows. -/
theorem finish_covered (ok : FrameOK g r I J) (v : L g) (d : D g) :
    Covers (Sum.elim (native (g:=g)) (eRole (r:=r) (side:=true))) g.lanes
      (finish g (native v) d) := by
  let src := (Sum.elim (native (g:=g)) (eRole (r:=r) (side:=true)))
  change Covers src _ _
  apply Covers.cons (src:=src) (.inl v) d
  apply Covers.across
  intro b
  change Covers src _ (if g.dst b v then _ else [])
  simp only [ok.dst,decide_eq_true_eq]
  split
  next h => exact Covers.single (src:=src) (.inr ⟨v,b,h⟩) d 1
  next => exact Covers.nil

open InterchangeROMStage (Frame)
open InterchangeROMStage.Frame (Realization)

theorem frame_ok {f : Frame} (r : Realization f) (p lanes : ℕ)
    (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ) :
    FrameOK (fromFrame f r.rank p lanes minor base query) r.rect (r.sel true) (r.sel false) where
  src b v := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact r.incident_iff false v b
  dst b v := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact r.incident_iff true v b
  row i := congrArg (·.getD 0) (r.minor_get true i)
  col i := congrArg (·.getD 0) (r.minor_get false i)

theorem slot_injective {f : Frame} (r : Realization f) (n lanes : ℕ) :
    Function.Injective (slot r n lanes) := by
  rintro ⟨u,d⟩ ⟨v,k⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (r.code_injective n h₁) (Fin.ext h₂)

/-- Every term in each of the five literal gates lies in its actual input bank. -/
theorem frame_covered {f : Frame} (r : Realization f) (p lanes : ℕ)
    (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ) (tag : Fin 5)
    (o : r.Boundary (inputBoundary tag + 1) × Fin lanes) :
    let g := fromFrame f (f.minor true).length p lanes minor base query
    Covers (r.code (inputBoundary tag)) lanes (terms g tag (slot r (inputBoundary tag+1) lanes o)) := by
  dsimp only
  rw [r.minor_length true]
  have ok := frame_ok r p lanes minor base query
  fin_cases tag
  · exact partial_covered ok o.1 o.2
  · exact mix_covered ok o.1 o.2
  · exact scatter_covered ok o.1 o.2
  · exact collect_covered (g:=fromFrame f r.rank p lanes minor base query) o.1 o.2
  · exact finish_covered ok o.1 o.2

theorem frame_gate_value {f : Frame} (r : Realization f) (p : ℕ) [Fact p.Prime] (lanes : ℕ)
    (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ) (tag : Fin 5)
    (o : r.Boundary (inputBoundary tag+1) × Fin lanes) (x : Ground → ZMod p) :
    let g := fromFrame f (f.minor true).length p lanes minor base query
    value x (terms g tag (slot r (inputBoundary tag+1) lanes o)) =
      gateNative r p lanes minor base query tag (fun a d => x (slot r (inputBoundary tag) lanes (a,d))) o.1 o.2 := by
  dsimp only
  rw [r.minor_length true]
  let g := fromFrame f r.rank p lanes minor base query
  have ok := frame_ok r p lanes minor base query
  fin_cases tag
  · exact partial_correct ok x o.1 o.2
  · exact mix_correct ok x o.1 o.2
  · exact scatter_correct (p:=p) (g:=g) rfl ok x o.1 o.2
  · exact collect_correct (g:=g) (r:=r.rect) x o.1 o.2
  · exact finish_correct ok x o.1 o.2

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

theorem scalarOrder_tab {f : Frame} (r : Realization f) (n lanes : ℕ) :
    (scalarOrder r n lanes).tab (slot r n lanes) = expandRoles (f.bank n) lanes := by
  have axis (a : r.Boundary n) : (laneOrder lanes).tab (fun k => slot r n lanes (a,k)) =
      (List.range lanes).map (fun k => (r.code n a,k)) := by
    apply List.ext_getElem (by simp [Series.tab,laneOrder])
    intro i hi hi'
    simp [Series.tab,laneOrder,slot]
  rw [scalarOrder,Series.grouped,← r.order_tab n]
  rw [show (fun a => (laneOrder lanes).tab (fun k => slot r n lanes (a,k))) =
    (fun a => (List.range lanes).map fun k => (r.code n a,k)) from funext axis]
  simp only [expandRoles,Series.tab,List.flatMap_def,List.map_map,Function.comp_def]

/-- Reading the physical lookup table at a ground-letter tuple produces the
tuple specified by the native grouped stage at that address. -/
theorem frame_gate_lookup (c : Parameters) (r : Realization c.1) [Fact c.2.1.Prime] (tag : Fin 5)
    [Fintype (r.Boundary (inputBoundary tag))] (x : r.Boundary (inputBoundary tag) → D (decode c) → ZMod c.2.1) :
    let n := inputBoundary tag
    let inp := scalarOrder r n c.2.2.1
    let out := scalarOrder r (n+1) c.2.2.1
    let g := decode c
    let table := matrixTable c.2.1 inp.count (gateMatrix c (c.1.gate tag n))
    let src := stripe inp (fun a => numeral (x a.1 a.2).val)
    let dst := stripe out (fun b => numeral
      (gateNative r c.2.1 c.2.2.1 g.minor g.base g.query tag x b.1 b.2).val)
    RegisterLookup.read table src = dst ∧ (src,dst) ∈ table := by
  let n := inputBoundary tag
  let lanes := c.2.2.1
  let g := decode c
  let y : Ground → ZMod c.2.1 := Function.extend (slot r n lanes) (fun a => x a.1 a.2) (fun _ => 0)
  have hy (a : r.Boundary n × Fin lanes) : y (slot r n lanes a) = x a.1 a.2 :=
    (slot_injective r n lanes).extend_apply _ _ _
  have h := gate_lookup c (c.1.gate tag n) (scalarOrder r n lanes) (scalarOrder r (n+1) lanes)
    (slot r n lanes) (slot r (n+1) lanes) (scalarOrder_tab r n lanes).symm
    (scalarOrder_tab r (n+1) lanes).symm (slot_injective r n lanes)
    (fun b => frame_covered r c.2.1 lanes g.minor g.base g.query tag b) y
  have hv (b : r.Boundary (n+1) × Fin lanes) :
      value y (terms (decode c) (c.1.gate tag n).1 (slot r (n+1) lanes b)) =
        gateNative r c.2.1 lanes g.minor g.base g.query tag x b.1 b.2 := by
    have he := frame_gate_value r c.2.1 lanes g.minor g.base g.query tag b y
    have hy' : (fun a d => y (slot r (inputBoundary tag) lanes (a,d))) = x := by
      funext a d
      exact hy (a,d)
    rw [hy'] at he
    exact he
  dsimp only at h ⊢
  simpa only [hy,hv] using h

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTablePhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of the ground rectangle matrices on packed physical rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMTable LoomRegisters Space

theorem expandRoles_length (ts : List Role) (d : ℕ) : (expandRoles ts d).length = ts.length*d :=
  length_blocks ts d (fun a b => (a,b))

theorem command_eq (c : Parameters) (t : Frame.Table) :
    command c t = romPayload 0 (t.2.2.length*c.2.2.1) (spelledTable
      (matrixTable c.2.1 (t.2.1.length*c.2.2.1) (gateMatrix c t))) := by
  simp only [command,bytes,expandRoles_length]

theorem scalarOrder_count {f : Frame} (r : Frame.Realization f) (n lanes : ℕ) :
    (scalarOrder r n lanes).count = (f.bank n).length*lanes := by
  rw [← expandRoles_length,← scalarOrder_tab,Series.card]

/-- Each address and each payload position has independent ground inputs.
The compiled table threads the whole matrix through both physical levels. -/
theorem packed_gate (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime] (tag : Fin 5)
    [Fintype (r.Boundary (inputBoundary tag))] {A : Type} {Y : A → Type}
    (addr : Series A) (pay : (a : A) → Series (Y a))
    (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (active : 0 < (c.1.bank (inputBoundary tag)).length*c.2.2.1)
    (x : (a : A) → Y a → r.Boundary (inputBoundary tag) → D (decode c) → ZMod c.2.1)
    (env : Env) (deck : Deck) (base : ℕ) (hbase : DeckCap base deck) :
    let n := inputBoundary tag
    let t := c.1.gate tag n
    let g := decode c
    let inp := scalarOrder r n c.2.2.1
    let out := scalarOrder r (n+1) c.2.2.1
    let u := stripe inp (fun z => stripe addr fun a => stripe (pay a) fun k => numeral (x a k z.1 z.2).val)
    let v := stripe out (fun z => stripe addr fun a => stripe (pay a) fun k =>
      numeral (gateNative r c.2.1 c.2.2.1 g.minor g.base g.query tag (x a k) z.1 z.2).val)
    let T := charge c t addr.count width
    BoundedFits env (command c t) (pile 0 u deck) (pile 0 v deck) T (base+T) T := by
  classical
  let n := inputBoundary tag
  let t := c.1.gate tag n
  let g := decode c
  let lanes := c.2.2.1
  let : DecidableEq (r.Boundary n × Fin lanes) := Classical.decEq _
  let : BEq (r.Boundary n × Fin lanes) := instBEqOfDecidableEq
  let inp := scalarOrder r n lanes
  let out := scalarOrder r (n+1) lanes
  have cntI : inp.count = t.2.1.length*lanes := scalarOrder_count r n lanes
  have cntO : out.count = t.2.2.length*lanes := scalarOrder_count r (n+1) lanes
  have pos : 0 < inp.explore.length := by change 0 < inp.count; exact cntI.symm ▸ active
  let k := inp.explore[0]'pos
  have idx : inp.explore.idxOf k = 0 := inp.nodup.idxOf_getElem 0 pos
  let table := matrixTable c.2.1 inp.count (gateMatrix c t)
  let v := fun a j (z : r.Boundary n × Fin lanes) => numeral (x a j z.1 z.2).val
  let w := fun a j (z : r.Boundary (n+1) × Fin lanes) =>
    numeral (gateNative r c.2.1 lanes g.minor g.base g.query tag (x a j) z.1 z.2).val
  have run := romLayout_bounded inp out k addr pay width hw v w table
    (fun a j => frame_gate_lookup c r tag (x a j)) env deck base hbase
  have eq : spelledTable table = bytes c t := by
    simp only [bytes,expandRoles_length,table,cntI,lanes]
  dsimp only at run ⊢
  rw [idx,cntI,cntO,eq] at run
  simpa only [command,expandRoles_length,charge] using run

/-- A header is parked during the local matrix operation and restored at exit.
The bound requires capacity only on the actual incoming deck. -/
theorem underHeader_bounded {c : Cmd} (header u v : Tree) (time : ℕ) (env : Env)
    (leaf : ∀ d b, DeckCap b d → Fits env c (pile 0 u d) (pile 0 v d) time)
    (deck : Deck) (base : ℕ) (hbase : DeckCap base deck) :
    let T := 84*header.count+time+11
    BoundedFits env (InterchangeROM.underHeader c) (pile 0 (.fork header u) deck)
      (pile 0 (.fork header v) deck) T (base+((Tree.fork header u).count+T)) T := by
  have mv := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) header env (pile 0 u deck)
  have back := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) header env (pile 0 v deck)
  rw [pile_comm 1 _ deck 0 _ (by decide)] at mv back
  have full : Fits env (InterchangeROM.underHeader c) (pile 0 (.fork header u) deck)
      (pile 0 (.fork header v) deck) (84*header.count+time+11) :=
    (fits_pair (mv.join ((leaf _ _ (hbase.pile 1 header)).join (back.join (fits_pack _ _ _ _ _))))).mono
      (by omega)
  exact BoundedFits.of_fits full (fun i => by have := hbase.pile 0 (Tree.fork header u) i; omega) le_rfl

end InterchangeROMStageTable

namespace InterchangeROMStageTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMTable LoomRegisters Space

/-- Execution of a table in native bank order, with its newly computed tape
specified directly by the corresponding native operator. -/
theorem raw_gate_typed (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime] (tag : Fin 5)
    [Fintype (r.Boundary (inputBoundary tag))] {A : Type} {Y : A → Type}
    (addr : Series A) (pay : (a : A) → Series (Y a)) (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (active : 0 < (c.1.bank (inputBoundary tag)).length*c.2.2.1)
    (x : (a : A) → Y a → r.Boundary (inputBoundary tag) → D (decode c) → ZMod c.2.1)
    (header : Tree) (env : Env) (deck : Deck) (base : ℕ) (hbase : DeckCap base deck) :
    let n := inputBoundary tag
    let t := c.1.gate tag n
    let g := decode c
    let input := Tree.fork header (r.Tape n c.2.2.1 fun z d =>
      stripe addr fun a => stripe (pay a) fun k => numeral (x a k z d).val)
    let y := fun a k => gateNative r c.2.1 c.2.2.1 g.minor g.base g.query tag (x a k)
    let output := Tree.fork header (r.Tape (n+1) c.2.2.1 fun z d =>
      stripe addr fun a => stripe (pay a) fun k => numeral (y a k z d).val)
    let T := 84*header.count+charge c t addr.count width+11
    BoundedFits env (InterchangeROM.underHeader (command c t)) (pile 0 input deck) (pile 0 output deck)
      T (base+(input.count+T)) T := by
  apply underHeader_bounded _ _ _ _ _ _ deck base hbase
  intro d b hd
  exact (packed_gate c r tag addr pay width hw active x env d b hd).fits

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intermediate semantic banks of the eleven-stage rectangle script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage.Frame.Realization
open Interchange StageRoute StageScript InterchangeROMStageTable InterchangeROMRepair

variable {g : Frame} (r : Realization g) {X : Type}

theorem correctRoute_at (k : Fin 6) : r.CorrectRoute (routePos k) (r.srcAt k) (r.moveAt k) := by
  fin_cases k
  · exact r.prepare_correct
  · exact r.align_correct
  · exact r.gather_correct
  · exact r.distribute_correct
  · exact r.unalign_correct
  · exact r.restore_correct

variable (p lanes : ℕ) [Fact p.Prime]
  (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ)

private theorem wideGate_eq (tag : Fin 5) :
    r.wideGate p lanes minor base query tag = gateNative r p lanes minor base query tag := by
  funext v k d
  fin_cases tag
  · rcases k with k|⟨j,b⟩
    · rfl
    · exact Finset.sum_apply ..
  · rcases k with k|⟨j,i⟩
    · rfl
    · simp [wideGate,gateNative,mixTable,applyRows,Finset.sum_apply,mul_add]
  · rcases k with (v'|⟨j,w⟩)|⟨j,b⟩
    · rfl
    · simp [wideGate,gateNative,scatterTable,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : w = r.sel false k <;> simp [h]
    · simp [wideGate,gateNative,scatterTable,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : r.sel false k ∈ (r.rect b).sources <;> simp [h]
  · rfl
  · simp [wideGate,gateNative,finishTable,Finset.sum_apply]

variable (π : r.NativeMove → Equiv.Perm X) (data : Fin g.labels → X → Fin lanes → ZMod p)

theorem states_gate (tag : Fin 5) (u : r.Boundary (inputBoundary tag+1)) (a : X) :
    r.states p lanes minor base query π data (inputBoundary tag+1) u a =
      gateNative r p lanes minor base query tag
        (fun k => r.states p lanes minor base query π data (inputBoundary tag) k a) u := by
  rw [← r.wideGate_eq]
  fin_cases tag <;> rfl

end InterchangeROMStage.Frame.Realization

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageJoin
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joining the six sparse movements and five matrix scans on one live deck -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code Space InterchangeROM
  InterchangeROMStageTable Frame.Realization

private theorem rRate (r : Fin 6 → ℕ) (t : Fin 5 → ℕ) (k : Fin 6) :
    rate r t (routePos k) = r k := by fin_cases k <;> rfl

private theorem tRate (r : Fin 6 → ℕ) (t : Fin 5 → ℕ) (k : Fin 5) :
    rate r t (inputBoundary k) = t k := by fin_cases k <;> rfl

private theorem trace_sum (r : Fin 6 → ℕ) (t : Fin 5 → ℕ) :
    traceClock (rate r t) 0 11 = 23 + (∑ i, r i) + ∑ i, t i := by
  simp [traceClock,rate,Fin.sum_univ_succ]
  omega

/-- The six route clocks include the actual recursive ledgers. Every clock
occurs once. All operators use the same physical return and data ceilings. -/
theorem join_rawStage (c : Parameters) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd)
    (state : ℕ → Tree) (rr : Fin 6 → ℕ) (tt : Fin 5 → ℕ) (cap depth : ℕ) (env : Env)
    (term : (state 11).count ≤ cap)
    (move : ∀ k : Fin 6, ∀ deck b, DeckCap b deck →
      BoundedFits env (routeCommand (fun m => wordCmd (lookup charts m)) (c.1.route c.2.2.1 (routePos k)))
        (pile 0 (state (routePos k)) deck) (pile 0 (state (routePos k+1)) deck)
        (rr k) (b+cap) depth)
    (table : ∀ k : Fin 5, ∀ deck b, DeckCap b deck →
      BoundedFits env (underHeader (command c (c.1.gate k (inputBoundary k))))
        (pile 0 (state (inputBoundary k)) deck) (pile 0 (state (inputBoundary k+1)) deck)
        (tt k) (b+cap) depth)
    (deck : Deck) (b : ℕ) (hb : DeckCap b deck) :
    BoundedFits env (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd)
      (pile 0 (state 0) deck) (pile 0 (state 11) deck) (23+(∑ k,rr k)+∑ k,tt k)
      (b+cap) (depth+1) := by
  let ops := c.1.script c.2.2.1
  let moveWord := fun m => wordCmd (lookup charts m)
  have rt (k : Fin 6) :
      (ops[routePos k]?) = some (.inr (c.1.route c.2.2.1 (routePos k))) := by fin_cases k <;> rfl
  have gt (k : Fin 5) :
      (ops[inputBoundary k]?) = some (.inl (c.1.gate k (inputBoundary k))) := by fin_cases k <;> rfl
  have covering (i : ℕ) (hi : i < ops.length) :
      (∃ k, routePos k = i) ∨ (∃ k, inputBoundary k = i) := by
    change i < 11 at hi
    interval_cases i
    · exact .inl ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inr ⟨0,rfl⟩
    · exact .inl ⟨2,rfl⟩
    · exact .inr ⟨1,rfl⟩
    · exact .inl ⟨3,rfl⟩
    · exact .inr ⟨2,rfl⟩
    · exact .inl ⟨4,rfl⟩
    · exact .inr ⟨3,rfl⟩
    · exact .inl ⟨5,rfl⟩
    · exact .inr ⟨4,rfl⟩
  have step : ∀ i (hi : i < ops.length), ∀ d s, DeckCap s d →
      BoundedFits env (instruction (command c) moveWord ops[i]) (pile 0 (state i) d)
        (pile 0 (state (i+1)) d) (rate rr tt i) (s+cap) depth := by
    intro i hi d s hs
    obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := covering i hi
    · rw [(List.getElem_of_getElem? (rt k)).choose_spec,rRate]
      exact move k d s hs
    · rw [(List.getElem_of_getElem? (gt k)).choose_spec,tRate]
      exact table k d s hs
  have ran := execute_trace (command c) moveWord env state (rate rr tt) cap depth ops 0 term
    (fun i hi d s hs => by simpa only [Nat.zero_add] using step i hi d s hs) deck b hb
  change BoundedFits env _ _ _ (traceClock (rate rr tt) 0 11) _ _ at ran
  rw [trace_sum] at ran
  have cmd : program (command c) moveWord ops = rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd := by
    apply congrArg (fun f => program f moveWord ops)
    funext t
    exact command_eq c t
  rw [cmd] at ran
  exact ran

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native packed tapes at movement boundaries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStageTable Space

variable {g : Frame} (r : Realization g)

private theorem fill_code (n d : ℕ) (x : r.Boundary n → Fin d → Tree) (v : r.Boundary n) (j : Fin d) :
    r.fill n d x (r.code n v) j.val = x v j :=
  (slot_injective r n d).extend_apply _ _ (v,j)

private theorem blocks_fill (n d : ℕ) (x : r.Boundary n → Fin d → Tree) :
    Task.forest id (blocks (bank g n) d (r.fill n d x)) = r.Tape n d x := by
  rw [← r.cells_map]
  simp only [fill_code]
  rfl

theorem execute_route_typed {n lanes : ℕ} {src : r.Boundary (n+1) → r.Boundary n}
    {mv : r.Boundary (n+1) → r.NativeMove} (ok : r.CorrectRoute n src mv)
    (impl : Frame.Move → Cmd) (hdr : Tree) (x : r.Boundary n → Fin lanes → Tree)
    (y : r.Boundary (n+1) → Fin lanes → Tree)
    (time : r.Boundary (n+1) × Fin lanes → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ (b : r.Boundary (n+1)) (k : Fin lanes) rest base, DeckCap base rest →
      BoundedFits env (impl (r.operand (mv b))) (pile 0 (.fork hdr (x (src b) k)) rest)
        (pile 0 (y b k) rest) (time (b,k)) (base+S) D)
    (rest : Deck) (base : ℕ) (hbase : DeckCap base rest) :
    let v := Tree.fork hdr (r.Tape n lanes x)
    let w := Tree.fork hdr (r.Tape (n+1) lanes y)
    BoundedFits env (routeCommand impl (route g lanes n)) (pile 0 v rest) (pile 0 w rest)
      (((bank g (n+1)).length*lanes+2)*(160*(v.count+1)) + costSum time (r.cells (n+1) lanes))
      (base+170*(v.count+1)+w.count+S) (170*(v.count+1)+D) := by
  have h := r.execute_route ok impl hdr (r.fill n lanes x) (r.fill (n+1) lanes y) time S D env
    (fun b k rest base hb => by simpa only [fill_code] using child b k rest base hb)
    rest base hbase
  simpa only [packet,blocks_fill] using h

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageComplete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end execution of the grouped interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStageTable InterchangeROMTable Frame.Realization Space

variable {A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

/-- One actual P192 program performs all eleven operators of the typed paper stage.
The recursive movement clocks occur once per scalar row. -/
theorem run (header : Tree) (V T S D : ℕ) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd)
    (env : Env) (rowsTime : (k : Fin 6) → r.Boundary (routePos k+1) × Fin c.2.2.1 → ℕ)
    (active : ∀ k : Fin 5, 0 < (c.1.bank (inputBoundary k)).length*c.2.2.1)
    (volume : ∀ n ≤ 11, (runState c r addr payload π data header n).count ≤ V)
    (localTime : ∀ k, gateClock c header.count addr.count payload.count k ≤ T)
    (movement : ∀ (k : Fin 6) (z : r.Boundary (routePos k+1)) (d : Fin c.2.2.1) deck b,
      DeckCap b deck → BoundedFits env (wordCmd (lookup charts (r.operand (r.moveAt k z))))
        (pile 0 (.fork header (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)) deck)
        (pile 0 (runRow c r addr payload π data (routePos k+1) z d) deck)
        (rowsTime k (z,d)) (b+S) D)
    (deck : Deck) (b : ℕ) (hb : DeckCap b deck) :
    BoundedFits env (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd)
      (pile 0 (runState c r addr payload π data header 0) deck)
      (pile 0 (runState c r addr payload π data header 11) deck)
      (23 + (∑ k : Fin 6, (routeClock c V k + costSum (rowsTime k) (r.cells (routePos k+1) c.2.2.1))) +
        ∑ k, gateClock c header.count addr.count payload.count k)
      (b+max (V+T) (170*(V+1)+V+S)) (max T (170*(V+1)+D)+1) := by
  let tape := runState c r addr payload π data header
  refine join_rawStage c charts wordCmd tape
    (fun k => routeClock c V k + costSum (rowsTime k) (r.cells (routePos k+1) c.2.2.1))
    (gateClock c header.count addr.count payload.count) (max (V+T) (170*(V+1)+V+S))
    (max T (170*(V+1)+D)) env ?_ ?_ ?_ deck b hb
  · exact (volume 11 le_rfl).trans ((Nat.le_add_right _ _).trans (le_max_left ..))
  · intro k deck b live
    let n := routePos k
    have hn : n+1 ≤ 11 := by fin_cases k <;> decide
    have s₁ := volume n (by omega)
    have s₂ := volume (n+1) hn
    have h := r.execute_route_typed (r.correctRoute_at k) (fun v => wordCmd (lookup charts v)) header
      (runRow c r addr payload π data n) (runRow c r addr payload π data (n+1)) (rowsTime k) S D env
      (movement k) deck b live
    apply h.mono
    · apply Nat.add_le_add_right
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 160 (Nat.succ_le_succ s₁))
    · change b+170*((tape n).count+1)+(tape (n+1)).count+S ≤ _
      change (tape n).count ≤ V at s₁
      change (tape (n+1)).count ≤ V at s₂
      omega
    · change 170*((tape n).count+1)+D ≤ _
      change (tape n).count ≤ V at s₁
      omega
  · intro k deck b live
    let n := inputBoundary k
    let : Fintype (r.Boundary n) :=
      Fintype.ofEquiv (Fin (c.1.bank n).length) (r.indexEquiv n).symm
    let input := fun a (i : Y) (z : r.Boundary n) d => stages c r π data n z (a,i) d
    have h := raw_gate_typed c r k addr (fun _ => payload) payload.count (fun _ => le_rfl)
      (active k) input header env deck b live
    have y (a : A) (i : Y) (z : r.Boundary (n+1)) :
        gateNative r c.2.1 c.2.2.1 (decode c).minor (decode c).base (decode c).query k
          (input a i) z = stages c r π data (n+1) z (a,i) :=
      (r.states_gate _ _ _ _ _ π data k z (a,i)).symm
    simp only [y] at h
    have vk := volume n (by fin_cases k <;> decide)
    have tk := localTime k
    change BoundedFits env _ (pile 0 (tape n) deck) (pile 0 (tape (n+1)) deck) _
      (b+((tape n).count+gateClock c header.count addr.count payload.count k)) _ at h
    apply h.mono le_rfl _ (tk.trans (le_max_left ..))
    exact Nat.add_le_add_left ((Nat.add_le_add vk tk).trans (le_max_left ..)) _

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive request list of a literal Hamming stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  IntegerMultiplication.Strip Space InterchangeSpace InterchangeROMSequence

variable {g : Frame} (r : Realization g) (d : ℕ) {Q : Type}

theorem mem_ledger {qs : (k : Fin 6) → r.Field d k → List Q} {q : Q} :
    q ∈ r.ledger d qs ↔ ∃ k z, q ∈ qs k z := by
  constructor
  · intro h
    obtain ⟨k,_,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hw
    exact ⟨k,z,hz⟩
  · rintro ⟨k,z,hz⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨z,List.mem_flatMap.mpr ⟨z.1,(r.order _).complete _,List.mem_map.mpr
        ⟨z.2,List.mem_finRange _,rfl⟩⟩,hz⟩⟩

private theorem bill {A : Type} (l : List A) (q : A → List Q) (f : Q → ℕ) (M : ℕ) :
    costSum (fun a => M+costSum f (q a)) l = l.length*M+costSum f (l.flatMap q) := by
  induction l with
  | nil => simp [costSum]
  | cons a l ih =>
    simp only [costSum_cons,List.flatMap_cons,List.length_cons,Nat.succ_mul,ih]
    simp [costSum,List.sum_append]
    omega

private theorem sum_flat {A : Type} (l : List A) (q : A → List Q) (f : Q → ℕ) :
    costSum f (l.flatMap q) = costSum (fun a => costSum f (q a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [costSum,List.sum_append] at ih ⊢
    exact ih

theorem aggregate (qs : (k : Fin 6) → r.Field d k → List Q) (price : Q → ℕ) (M : ℕ) :
    (∑ k, costSum (fun z => M+costSum price (qs k z)) (r.cells (routePos k+1) d)) =
      (∑ k : Fin 6, ((bank g (routePos k+1)).length*d)*M) + costSum price (r.ledger d qs) := by
  simp only [bill,length_cells,Finset.sum_add_distrib]
  congr 1
  unfold ledger
  rw [sum_flat]
  change _ = ((List.finRange _).map _).sum
  rw [← List.ofFn_eq_map,List.sum_ofFn]

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolume
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of a rendered interchange bank on bounded-width packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable InterchangeROMTable

theorem numeral_size_le {p : ℕ} [NeZero p] (a : ZMod p) : (numeral a.val).count ≤ 2*p+1 := by
  change size (tally a.val) ≤ _
  rw [size_tally,tally_length]
  have := a.val_lt
  omega

theorem stream_size {A : Type} {Y : A → Type} {p : ℕ} [NeZero p] (addr : Series A)
    (pay : (a : A) → Series (Y a)) (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (v : (a : A) → Y a → ZMod p) :
    (stripe addr fun a => stripe (pay a) fun k => numeral (v a k).val).count + 1 ≤
      (addr.count*(width+1)+1) * (2*p+2) := by
  have inner (a : A) :
      (stripe (pay a) (fun k => numeral (v a k).val)).count ≤ width*(2*p+2)+1 := by
    have h := stripe_size (pay a) _ (2*p+1) (fun k => numeral_size_le (v a k))
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hw a)) _)
  have outer := stripe_size addr _ _ inner
  change _ ≤ addr.count*(width*(2*p+2)+2)+1 at outer
  calc
    _ ≤ addr.count*(width*(2*p+2)+2)+2 := by omega
    _ ≤ addr.count*(width*(2*p+2)+(2*p+2))+(2*p+2) := by gcongr <;> omega
    _ = _ := by ring

private theorem forest_size (xs : List Tree) (B : ℕ) (h : ∀ x ∈ xs, x.count+1 ≤ B) :
    (Task.forest id xs).count ≤ xs.length*B+1 := by
  induction xs with
  | nil => simp [Task.forest,Tree.count]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have rest := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    simp only [Task.forest_cons,Tree.count,List.length_cons,Nat.succ_mul,id_eq]
    omega

theorem packet_size {A : Type} {p : ℕ} (addr : Series A) (width : ℕ) (header : Tree)
    (xs : List Tree) (h : ∀ t ∈ xs, t.count+1 ≤ (addr.count*(width+1)+1)*(2*p+2)) :
    (packet header xs).count+1 ≤ (xs.length*(2*p+2)+4)*mass header addr.count width := by
  have forest := forest_size _ _ h
  let m := mass header addr.count width
  have quantity : addr.count*(width+1)+1 ≤ m := by dsimp [m,mass]; omega
  have hh : header.count ≤ m := by dsimp [m,mass]; omega
  have one : 1 ≤ m := by dsimp [m,mass]; omega
  calc
    _ ≤ header.count + xs.length*((addr.count*(width+1)+1)*(2*p+2))+3 := by
      change header.count + (Task.forest id xs).count + 1 + 1 ≤ _
      omega
    _ ≤ m + xs.length*(m*(2*p+2)) + 3*m := by gcongr; omega
    _ = _ := by dsimp only [m] <;> ring

theorem typed_size {A : Type} {Y : A → Type} {p : ℕ} [NeZero p] {f : InterchangeROMStage.Frame}
    (r : f.Realization) (n d : ℕ) (addr : Series A) (pay : (a : A) → Series (Y a)) (width : ℕ)
    (hw : ∀ a, (pay a).count ≤ width)
    (x : (a : A) → Y a → r.Boundary n → Fin d → ZMod p) (header : Tree) :
    (Tree.fork header (r.Tape n d (fun z j => stripe addr (fun a => stripe (pay a)
      (fun k => numeral (x a k z j).val))))).count+1 ≤
      ((f.bank n).length*d*(2*p+2)+4)*mass header addr.count width := by
  let rows := (scalarOrder r n d).tab fun z => stripe addr (fun a => stripe (pay a)
    (fun k => numeral (x a k z.1 z.2).val))
  have h := packet_size (p:=p) addr width header rows (by
    intro t ht
    obtain ⟨z,rfl⟩ := (Series.elements _ _ _).mp ht
    exact stream_size addr pay width hw (fun a k => x a k z.1 z.2))
  unfold Frame.Realization.Tape stripe
  simpa only [packet,rows,stripe,Series.card,scalarOrder_count] using h

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeCoefficient
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable bounds over the finite rectangle stage

One coefficient bounds the number of ground slots at each bank boundary.
Another bounds the physical table factor at each of the five local matrix gates. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume

open InterchangeROMStage InterchangeROMStageTable LoomRegisters

theorem slots_le (c : Parameters) (n : Fin 12) : slots c n.val ≤ slotMax c :=
  le_trans (Finset.single_le_sum (f:=fun t : Fin 12 => slots c t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)) (Nat.le_succ _)

theorem slots_le_any (c : Parameters) (n : ℕ) : slots c n ≤ slotMax c := by
  by_cases h : n < 12
  · exact slots_le c ⟨n,h⟩
  · obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show 11 ≤ n from by omega)
    rw [show n = k+11 from by omega]
    exact slots_le c ⟨11,by decide⟩

theorem gateFactor_le (c : Parameters) (tag : Fin 5) : gateFactor c tag ≤ gateMax c :=
  le_trans (Finset.single_le_sum (f:=gateFactor c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ tag))
    (Nat.le_succ _)

/-- Independent of address count, payload width and placement in the program. -/
theorem charge_le_factor (c : Parameters) (tag : Fin 5) (a w : ℕ) :
    _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.charge c (c.1.gate tag (inputBoundary tag)) a w ≤ gateMax c * (a*(w+1)+1) :=
  Nat.mul_le_mul_right _ (gateFactor_le c tag)

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeBounds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective local time and space allowances for the entire grouped stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable

theorem uniform_typed {A : Type} {Y : A → Type} (c : Parameters) [NeZero c.2.1]
    (r : Frame.Realization c.1) (n : ℕ) (addr : Series A) (pay : (a : A) → Series (Y a))
    (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (x : (a : A) → Y a → r.Boundary n → Fin c.2.2.1 → ZMod c.2.1) (header : Tree) :
    (Tree.fork header (r.Tape n c.2.2.1 (fun z j => stripe addr fun a => stripe (pay a)
      fun k => InterchangeROMTable.numeral (x a k z j).val))).count+1 ≤
        packetFactor c*mass header addr.count width := by
  apply (typed_size r n _ addr pay width hw x header).trans
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (slots_le_any c n)) _)

private theorem factor_bounds (c : Parameters) :
    ((slotMax c+2)*160)*packetFactor c ≤ localFactor c ∧
    171*packetFactor c ≤ localFactor c ∧
    packetFactor c + (gateMax c + 95) ≤ localFactor c := by
  unfold localFactor
  rw [Nat.add_mul ((slotMax c+2)*160) 172 (packetFactor c)]
  omega

theorem route_local (c : Parameters) (n V W m : ℕ)
    (hi : V+1 ≤ packetFactor c*m) (ho : W ≤ packetFactor c*m) :
    (slots c (n+1)+2)*(160*(V+1)) ≤ localFactor c*m ∧
      170*(V+1)+W ≤ localFactor c*m := by
  obtain ⟨rt,rs,_⟩ := factor_bounds c
  constructor
  · calc
      _ ≤ (slotMax c+2)*(160*(packetFactor c*m)) :=
        Nat.mul_le_mul (Nat.add_le_add_right (slots_le_any c _) _) (Nat.mul_le_mul_left _ hi)
      _ = (((slotMax c+2)*160)*packetFactor c)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ rt
  · calc
      _ ≤ 170*(packetFactor c*m)+packetFactor c*m := Nat.add_le_add (Nat.mul_le_mul_left _ hi) ho
      _ = (171*packetFactor c)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ rs

theorem gate_local (c : Parameters) (tag : Fin 5) (header : Tree) (records w V : ℕ)
    (hi : V ≤ packetFactor c * mass header records w) :
    let m := mass header records w
    let t := 84*header.count + _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.charge c (c.1.gate tag (inputBoundary tag)) records w + 11
    t ≤ localFactor c*m ∧ V+t ≤ localFactor c*m := by
  let m := mass header records w
  have q : records*(w+1)+1 ≤ m := by dsimp [m,mass]; omega
  have h : header.count ≤ m := by dsimp [m,mass]; omega
  have hm : 1 ≤ m := by dsimp [m,mass]; omega
  have clk := (charge_le_factor c tag records w).trans (Nat.mul_le_mul_left _ q)
  have total : V+(84*header.count+_root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.charge c (c.1.gate tag (inputBoundary tag)) records w+11) ≤ localFactor c*m := calc
    _ ≤ packetFactor c*m+(84*m+gateMax c*m+11*m) := by dsimp only [m] at *; omega
    _ = (packetFactor c+(gateMax c+95))*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (factor_bounds c).2.2
  exact ⟨by change _ ≤ localFactor c*m; omega,total⟩

/-- The exact eleven-instruction clock from the physical composition includes
one copy of the six movement ledgers. -/
theorem clock (c : Parameters) (m : ℕ) (hm : 1 ≤ m) (rr ledger : Fin 6 → ℕ) (tt : Fin 5 → ℕ)
    (route : ∀ k, rr k ≤ localFactor c*m + ledger k)
    (gate : ∀ k, tt k ≤ localFactor c*m) :
    23 + (∑ k, rr k) + ∑ k, tt k ≤ stageFactor c*m + ∑ k, ledger k := by
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => route k)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => gate k)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h₁ h₂
  unfold stageFactor
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end stage resource bounds on the native payload trajectory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  InterchangeROM InterchangeROMStage InterchangeROMStage.Frame.Realization InterchangeROMStageTable

variable {A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

/-- The live tree at every boundary fits the same schedule-dependent envelope. -/
theorem runState_size (header : Tree) (n : ℕ) :
    (runState c r addr payload π data header n).count+1 ≤
      packetFactor c*mass header addr.count payload.count :=
  uniform_typed c r n addr (fun _ => payload) payload.count (fun _ => le_rfl)
    (fun a i z d => stages c r π data n z (a,i) d) header

/-- Only the recursive movement calls contribute to the additional time and
peak allowances. All local bank sizes and matrix scans are paid by effective
functions of the serialized stage and the live input mass. -/
theorem native (header : Tree) (S D : ℕ) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd)
    (env : Env) (rowsTime : (k : Fin 6) → r.Boundary (routePos k+1) × Fin c.2.2.1 → ℕ)
    (active : ∀ k : Fin 5, 0 < (c.1.bank (inputBoundary k)).length*c.2.2.1)
    (movement : ∀ (k : Fin 6) (z : r.Boundary (routePos k+1)) (d : Fin c.2.2.1) deck b,
      DeckCap b deck → BoundedFits env (wordCmd (lookup charts (r.operand (r.moveAt k z))))
        (pile 0 (.fork header (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)) deck)
        (pile 0 (runRow c r addr payload π data (routePos k+1) z d) deck)
        (rowsTime k (z,d)) (b+S) D)
    (deck : Deck) (b : ℕ) (hb : DeckCap b deck) :
    let m := mass header addr.count payload.count
    BoundedFits env (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd)
      (pile 0 (runState c r addr payload π data header 0) deck)
      (pile 0 (runState c r addr payload π data header 11) deck)
      (stageFactor c*m + ∑ k, costSum (rowsTime k) (r.cells (routePos k+1) c.2.2.1))
      (b+(localFactor c*m+S)) (localFactor c*m+D+1) := by
  let m := mass header addr.count payload.count
  let V := packetFactor c*m - 1
  let B := localFactor c*m
  let T := B-V
  have hm : 1 ≤ m := by dsimp [m,mass]; omega
  have bound (n : ℕ) := runState_size c r addr payload π data header n
  have vol (n : ℕ) : (runState c r addr payload π data header n).count ≤ V := by
    have h := bound n
    change _ ≤ packetFactor c*m at h
    dsimp only [V]
    omega
  have plus : V+1 ≤ packetFactor c*m := by
    have h := bound 0
    change _ ≤ packetFactor c*m at h
    dsimp only [V]
    omega
  have v0 := Nat.le_of_succ_le plus
  have rt (k : Fin 6) := route_local c (routePos k) V V m plus v0
  have space : 170*(V+1)+V ≤ B := (rt 0).2
  have vmax : V ≤ B := by omega
  have gt (k : Fin 5) : gateClock c header.count addr.count payload.count k ≤ T := by
    have h := (gate_local c k header addr.count payload.count V v0).2
    change V+gateClock c header.count addr.count payload.count k ≤ B at h
    dsimp only [T]
    omega
  have result := InterchangeROMStage.run c r addr payload π data header V T S D charts wordCmd env rowsTime active
    (fun n _ => vol n) gt movement deck b hb
  let ledger (k : Fin 6) := costSum (rowsTime k) (r.cells (routePos k+1) c.2.2.1)
  have tt (k : Fin 5) : gateClock c header.count addr.count payload.count k ≤ B :=
    (gt k).trans (Nat.sub_le ..)
  have tm := clock c m hm (fun k => routeClock c V k+ledger k) ledger
    (gateClock c header.count addr.count payload.count)
    (fun k => Nat.add_le_add_right (rt k).1 _) tt
  apply result.mono tm
  · change b+max (V+T) (170*(V+1)+V+S) ≤ b+(B+S)
    dsimp only [T]; omega
  · change max T (170*(V+1)+D)+1 ≤ B+D+1
    dsimp only [T]; omega

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact open-recursion contract of the generated rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  Space InterchangeSpace Frame.Realization InterchangeROMStageVolume InterchangeROMStageTable
  InterchangeROMSequence

variable {Q A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

theorem step_q684_oai (job : Job Q) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd) (header : Tree)
    (requests : (k : Fin 6) → r.Field c.2.2.1 k → List Q) (W S D : ℕ)
    (active : ∀ k : Fin 5, 0 < (c.1.bank (inputBoundary k)).length*c.2.2.1)
    (movement : ∀ k z d, Step job (wordCmd (lookup charts (r.operand (r.moveAt k z)))) header
      (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)
      (runRow c r addr payload π data (routePos k+1) z d) (requests k (z,d)) W S D) :
    let m := mass header addr.count payload.count
    Step job (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd) header
      (r.Tape 0 c.2.2.1 (runRow c r addr payload π data 0))
      (runState c r addr payload π data header 11)
      (r.ledger c.2.2.1 requests) (stageFactor c*m+fieldCount c.1 c.2.2.1*W)
      (localFactor c*m+S) (localFactor c*m+D+1) := by
  dsimp only
  intro parent env price size depth children deck base live
  let qs := r.ledger c.2.2.1 requests
  let time := fun k (z : r.Field c.2.2.1 k) => W+costSum price (requests k z)
  let acc := childPeak size qs
  let stack := childPeak depth qs
  have member {k : Fin 6} {z : r.Field c.2.2.1 k} {q : Q} (hq : q ∈ requests k z) : q ∈ qs :=
    (r.mem_ledger _).mpr ⟨k,z,hq⟩
  have localRun (k : Fin 6) (z : r.Boundary (routePos k+1)) (d : Fin c.2.2.1)
      (rest : Deck) (b : ℕ) (hrest : DeckCap b rest) :
      BoundedFits (parent::env) (wordCmd (lookup charts (r.operand (r.moveAt k z))))
        (pile 0 (.fork header (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)) rest)
        (pile 0 (runRow c r addr payload π data (routePos k+1) z d) rest)
        (time k (z,d)) (b+(S+acc)) (D+stack) := by
    have h := movement k z d parent env price size depth
      (fun q hq => children q (member hq)) rest b hrest
    have u := childPeak_le size (requests k (z,d)) acc (fun q hq => le_childPeak size (member hq))
    have v := childPeak_le depth (requests k (z,d)) stack (fun q hq => le_childPeak depth (member hq))
    exact h.mono le_rfl (by omega) (by omega)
  have run := native c r addr payload π data header (S+acc) (D+stack) charts wordCmd
    (parent::env) time active localRun deck base live
  have total := r.aggregate c.2.2.1 requests price W
  rw [← Finset.sum_mul] at total
  change (∑ k : Fin 6, costSum (time k) (r.cells (routePos k+1) c.2.2.1)) =
    fieldCount c.1 c.2.2.1*W+costSum price qs at total
  dsimp only at run
  rw [total] at run
  simpa only [costSum,runState,Nat.add_assoc,Nat.add_right_comm _ stack 1,acc,stack,qs] using run

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMStage.step_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMStage.step_q684_oai
