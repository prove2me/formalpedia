-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:24:13.710027+00:00
-- url     : https://prove2.me/submissions/2f741f60-2b9d-4627-9695-01908b1e0a12

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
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
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_9a.hex_44.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_routed_open_q684

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Fold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

section Sums
variable {X Y : Type*}

theorem costSum_mul (c : ℕ) (t : X → ℕ) (l : List X) :
    costSum (fun x => c*t x) l = c*costSum t l := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.mul_add]

end Sums

end Code

end IntegerMultiplication
end Computability
end OAI
end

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchIndices
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting a radix digit into a batch index and an independent row

Arrange a radix-`b` digit in groups of `W` consecutive values. Complete the last
partial group by repeating digit values cyclically from zero. After independent
row processing, the quotient and remainder select each genuine digit uniquely.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows

variable {b W : ℕ}

theorem groups_volume_le_twice (hW : 0 < W) (hWb : W ≤ b) :
    W * groups b W ≤ 2 * b := by
  have := groups_volume_lt (b := b) hW
  omega

theorem group_mul_add_row (hW : 0 < W) (i : Fin b) :
    (group hW i).val * W + (row hW i).val = i.val := by
  simpa only [group, row, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div i.val W

@[simp] theorem select_row_group (hb : 0 < b) (hW : 0 < W) (i : Fin b) :
    select hb (row hW i) (group hW i) = i := by
  apply Fin.ext
  change ((group hW i).val * W + (row hW i).val) % b = _
  rw [group_mul_add_row, Nat.mod_eq_of_lt i.isLt]

/-- `P` arbitrary prefixes and `R` arbitrary suffix positions are spectators.
Every one of the `W` rows has volume `P * groups b W * R`. -/
theorem row_volume_le (hW : 0 < W) (hWb : W ≤ b) (P R : ℕ) :
    W * (P * groups b W * R) ≤ 2 * (P * b * R) := by
  calc
    _ = P * (W * groups b W) * R := by ac_rfl
    _ ≤ P * (2 * b) * R := Nat.mul_le_mul_right R
      (Nat.mul_le_mul_left P (groups_volume_le_twice hW hWb))
    _ = _ := by ac_rfl

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical batching by the leading radix digit of an interchange

The input is flat in prefix, digit, suffix order. A row is flat in prefix,
batch, suffix order. P192's sequential stack programs carve out suffix blocks
and transpose a fixed digit index, with no random reads of the stream. The
incomplete final batch reuses earlier digits in that fibre. The reverse scan
copies only the genuine slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows
open IntegerMultiplication.Code IntegerMultiplication.Strip

variable {I : Type} {P T : I → Type} (p : (i : I) → Series (P i)) (t : (i : I) → Series (T i))
variable {w : I → ℝ} {input : I → Tree}

/-- Measuring cells on the actual flat streams gives the space shrinkage used
for a smaller recursive call, including the padded last batch. -/
theorem row_layout_volume {b W : ℕ} (hW : 0 < W) (hWb : W ≤ b) (i : I) :
    W * (layout p t (groups b W) i).count ≤ 2 * (layout p t b i).count := by
  simpa only [layout, Series.count_cart, Series.count_natural] using
    row_volume_le hW hWb (p i).count (t i).count

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Batching a central interchange in the native spectator layout

The first digit of the earlier field lives at the end of the prefix tape.
Each child has the same coordinate order, with this digit replaced by a
quotient spectator. Prefix dimensions, the gap, and the suffix may all vary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I J : Type} {n b : ℕ} (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

@[simp] theorem gather_padded {W : ℕ} (hb : 0 < b) (hW : 0 < W)
    (v : Value (J:=J) (b:=b) P G B f b) :
    gather P G B f hW (padded (W:=W) P G B f hb v) = v := by
  funext i a
  simp [gather,padded]

variable {r : Regime I} {l : I → ℕ} {input : I → Tree}

/-- Packing into fewer rows than leading digit values preserves the permitted
range of a spectator dimension. -/
theorem groups_bounds {W b : ℕ} (hW : 0 < W) (hb : W < b) :
    2 ≤ BatchRows.groups b W ∧ BatchRows.groups b W ≤ b := by
  refine ⟨?_, (ceilDiv_le_iff_le_mul hW).mpr (Nat.le_mul_of_pos_left _ hW)⟩
  have h := BatchRows.le_groups_volume (b:=b) hW
  by_contra! h'
  have := (Nat.mul_le_mul_left W (show BatchRows.groups b W ≤ 1 by omega)).trans_eq (Nat.mul_one W)
  omega

/-- The same domain cardinality used by the native recursive calls satisfies
the required shrinkage, for any number of spectator prefixes. -/
theorem row_volume {W : ℕ} (hW : 0 < W) (hWb : W ≤ b) (i : I) :
    W * (rows (b:=b) ord P G B f (BatchRows.groups b W) i).count ≤
      2 * (rows (b:=b) ord P G B f b i).count := by
  rw [← (view (b:=b) ord P G B f (BatchRows.groups b W) i).cost,
    ← (view (b:=b) ord P G B f b i).cost]
  exact BatchRows.row_layout_volume _ _ hW hWb i

/-- Exact rational volume ratio for every individual native row, including
its padded final group and all spectator coordinates. -/
theorem row_volume_exact (W : ℕ) (i : I) :
    b * (rows (b:=b) ord P G B f (BatchRows.groups b W) i).count =
      BatchRows.groups b W * (rows (b:=b) ord P G B f b i).count := by
  rw [← (view (b:=b) ord P G B f (BatchRows.groups b W) i).cost,
    ← (view (b:=b) ord P G B f b i).cost]
  simp only [BatchRows.layout, Series.count_cart, Series.count_natural]
  ac_rfl

end BatchFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRectangle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_align _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_idle _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_unalign _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared label transfers for interchange

The rank part of a query uses selected *actual* rows and columns. This matters
for routing: only these rows and columns have the rectangle incidence bounds.
All the sums below use the same common address at both occurrences of a source.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open scoped BigOperators

variable {K L : Type*} [Field K] [Fintype L]

variable {B E : Type*} [Fintype B] [AddCommGroup E] [Module K E]
variable [DecidableEq L]

theorem applyRows_mul {I J H : Type*} [Fintype J] [Fintype H]
    (M : Matrix I J K) (N : Matrix J H K) (x : H → E) :
    applyRows (M * N) x = applyRows M (applyRows N x) := by
  ext1 i
  simp only [applyRows, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

omit [Fintype L] in
/-- A selected row or column of the label matrix can be gathered or distributed
using only its incident rectangles. The maps select original source and
destination labels and need not be surjective. -/
theorem selected_applyRows {I J : Type*} [Fintype J]
    (r : B → Rectangle L) (dest : I → L) (src : J → L) (x : J → E) (i : I) :
    applyRows ((rectangleMatrix (K := K) r).submatrix dest src) x i =
      (∑ j, if dest i = src j then x j else 0) +
      ∑ b, if dest i ∈ (r b).destinations then
        ∑ j, if src j ∈ (r b).sources then x j else 0 else 0 := by
  classical
  simp only [applyRows, Matrix.submatrix_apply, rectangleMatrix, Matrix.of_apply,
    add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hi : dest i ∈ (r b).destinations <;> simp [hi]

theorem rectangleMatrix_apply (r : B → Rectangle L) (x : L → E) (w : L) :
    applyRows (rectangleMatrix (K := K) r) x w = x w + rectangleSum r x w := by
  simpa [rectangleSum, ← Finset.sum_filter, Finset.filter_mem_eq_inter] using
    selected_applyRows (K := K) r id id x w

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.commonWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.labelWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.localWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.prepareWord_price _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_address _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_align _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_idle _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.routeWord_price_unalign _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared rectangle routing for one sum of address changes

Reserve positions are prepared once per source incidence. The query-dependent sums
stay in their rectangle coordinates except for terms incident to selected basis rows
and columns. Destination contributions from every query accumulate before the reserve
positions are restored.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageRoute

open StageLedger

variable {L B Q H E K Addr : Type} [DecidableEq L] [Fintype B] [Fintype L]
  [Fintype H] [Fintype Q] [AddCommGroup E] [Field K] [Module K E]

namespace Layout

variable {r : B → Rectangle L} {I J : H → L}

omit [DecidableEq L] [Fintype B] [Fintype L] [Fintype Q] [Fintype H] in
theorem source_at (g : Layout r Q Addr) (j : Q) (e : Endpoint r false) (a : Addr) :
    (g.prepareSrc e).symm ((g.localSrc j e).symm a) = (g.S j e.1).symm (g.C j e.2 a) := by
  rw [← g.source_triangle j e]
  simp

omit [DecidableEq L] [Fintype B] [Fintype L] [Fintype Q] [Fintype H] in
theorem dest_at (g : Layout r Q Addr) (j : Q) (e : Endpoint r true) (a : Addr) :
    g.C j e.2 (g.localDst j e (g.prepareDst e a)) = g.T j e.1 a :=
  DFunLike.congr_fun (g.target_triangle j e) a

end Layout

open StageScript

variable (r : B → Rectangle L) (I J : H → L)

omit [Fintype L] in
private theorem incident_sum (w : L) (z : B → E) :
    ∑ b : Incident r true w, z b = ∑ b, if w ∈ (r b).destinations then z b else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) z).symm

theorem corrected_value (M : Matrix H H K)
    (hM : (rectangleMatrix (K := K) r).submatrix id J * M *
        (rectangleMatrix r).submatrix I id = rectangleMatrix r)
    (x : L → E) (w : L) :
    let y := mixedValue r I M x
    singletonValue J y w + ∑ b : Incident r true w, rectangleValue r J x y b = x w := by
  classical
  let P := rectangleMatrix (K := K) r
  let y := mixedValue r I M x
  have hy : y = applyRows M (applyRows (P.submatrix I id) x) := by
    apply congrArg (applyRows M)
    funext i
    rw [incident_sum r (I i) (partialValue r x)]
    exact (rectangleMatrix_apply (K := K) r x (I i)).symm
  have hs := selected_applyRows (K := K) r id J y w
  simp only [id_eq] at hs
  have hz : applyRows (P.submatrix id J) y w = x w + rectangleSum r x w := by
    rw [hy, ← applyRows_mul, ← applyRows_mul]
    erw [hM]
    exact rectangleMatrix_apply r x w
  change singletonValue J y w + ∑ b : Incident r true w, rectangleValue r J x y b = x w
  simp only [rectangleValue, Finset.sum_sub_distrib]
  rw [← add_sub_assoc, incident_sum r w (partialValue r x),
    incident_sum r w (fun b => ∑ i, if J i ∈ (r b).sources then y i else 0)]
  change (singletonValue J y w + _) - rectangleSum r x w = x w
  unfold singletonValue
  rw [← hs, hz, add_sub_cancel_right]

variable {r : B → Rectangle L} (g : Layout r Q Addr) (X : L → Addr → E)

omit [Fintype H] in
theorem eval_partials : eval g.perm (partials r I J) X = partialBank g X := by
  funext u a
  cases u with
  | inl => rfl
  | inr t =>
    rcases t with ⟨j,b⟩
    change (∑ v : (r b).sources,
      X v ((g.prepareSrc ⟨v.1,b,v.2⟩).symm ((g.localSrc j ⟨v.1,b,v.2⟩).symm a))) = _
    simp_rw [g.source_at]
    exact Finset.sum_coe_sort (r b).sources (aligned g X j (g.C j b a))

theorem eval_mix (M : Matrix H H K) :
    eval g.perm (mix r I J M) (partialBank g X) = mixedBank I g X M := by
  funext u a
  cases u with
  | inl => rfl
  | inr t =>
    rcases t with ⟨j,i⟩
    apply congrArg (fun z => applyRows M z i)
    funext k
    change X (I k) ((g.S j (I k)).symm a) +
      (∑ b : Incident r true (I k),
        partialValue r (aligned g X j (g.C j b ((g.C j b).symm a))) b) = _
    simp only [Equiv.apply_symm_apply]
    rfl

theorem eval_scatter (M : Matrix H H K) :
    eval g.perm (scatter r I J) (mixedBank I g X M) = scatterBank I J g X M := by
  funext u a
  rcases u with (w | ⟨j,b⟩)
  · rcases w with (w | ⟨j,w⟩)
    · rfl
    · change (∑ i, if w = J i then mixedValue r I M (aligned g X j (g.T j (J i) a)) i
          else 0) = ∑ i, if w = J i then mixedValue r I M (aligned g X j (g.T j w a)) i else 0
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [hi]
      · rfl
  · rfl

/-- Running the finite bank script computes the full sum of swaps on every input
row and address. Only the equality between the selected submatrix product and the
label matrix is needed, allowing the nonsingular minor to be chosen once per stage. -/
theorem eval_stage (M : Matrix H H K)
    (hM : (rectangleMatrix (K := K) r).submatrix id J * M *
        (rectangleMatrix r).submatrix I id = rectangleMatrix r)
    (A₀ : E →+ E) (A : Q → E →+ E) (w : L) (a : Addr) :
    eval g.perm (stage r I J M A₀ A) X w a =
      A₀ (X w a) + ∑ j, A j (X w ((g.S j w).symm (g.T j w a))) := by
  simp only [stage, eval_seq, eval_partials, eval_mix, eval_scatter]
  let x j := aligned g X j (g.T j w a)
  let y j := mixedValue r I M (x j)
  change A₀ (X w a) + (∑ j, A j (singletonValue J (y j) w)) +
    (∑ b : Incident r true w, ∑ j, A j (scatterBank I J g X M (.inr (j,b.1))
      (g.localDst j ⟨w,b⟩ (g.prepareDst ⟨w,b⟩ a)))) = _
  have hd (b : Incident r true w) (j : Q) :
      scatterBank I J g X M (.inr (j,b.1)) (g.localDst j ⟨w,b⟩ (g.prepareDst ⟨w,b⟩ a)) =
        rectangleValue r J (x j) (y j) b := by
    simp only [scatterBank, g.dest_at j ⟨w,b⟩]
    rfl
  simp_rw [hd]
  rw [add_assoc, Finset.sum_comm (s := Finset.univ (α := Incident r true w)), ← Finset.sum_add_distrib]
  apply congrArg (A₀ (X w a) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_sum, ← map_add]
  exact congrArg (A j) (corrected_value r I J M hM (x j) w)

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportDomain
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing full field permutations in the physical address domain

P192's square records the two field arrays and the prefix, gap and suffix.
Conjugating a field permutation by this square keeps all three spectators and
identifies its execution with the native recreation of its lag instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support
open IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

variable {b : ℕ} [NeZero b] {J : Type} (P G B : Tape) {f : ℕ}

variable {L Bx Q H : Type} {r : Bx → Rectangle L}

theorem extendLayout_diagonal (g : StageRoute.Layout r Q (Duplex J (Tower b f))) (j : Q) (x : L)
    {e : Equiv.Perm (Duplex J (Tower b f))} (h : (g.S j x).trans (g.T j x).symm = e) :
    ((extendLayout P G B g).S j x).trans ((extendLayout P G B g).T j x).symm =
      extendDomain P G B e := by
  change (extendDomain P G B _).trans (extendDomain P G B _).symm = _
  rw [extendDomain_symm, extendDomain_trans, h]

end Interchange.Support

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise finite tables on separately stored streams

The data algebra of the revised interchange may have odd characteristic. A
fixed table on its symbols can be compiled directly, including a dense
linear map on a fixed batch of independent rows. Stream length and contents
are inputs. The number of rows and the table determine the finite program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication.Code IntegerMultiplication.Strip

private theorem forest_agree {X : Type} {f g : X → Tree} (l : List X)
    (h : Task.forest f l = Task.forest g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Task.forest_cons, Tree.fork.injEq] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private theorem stripe_symbols_injective {K A : Type} (rows : Series K)
    {symbol : A → Tree} (hs : Function.Injective symbol) :
    Function.Injective (fun x : K → A => stripe rows (symbol ∘ x)) := by
  intro a b h
  simp only [stripe_simple] at h
  exact funext fun k => hs (forest_agree rows.explore h k (rows.complete k))

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_outside _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_slot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One spectral conversion on the P192 stack machine

The machine parks the original data and comparison mask, calls the child interchange on
one copy, and zips its returned row with the parked streams. A fixed finite lookup at each
record computes the forward or inverse two-point coordinate change. Equal fields select the
identity operation. The recursive call ledger contains one entry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralStep

open IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The table implements precisely the forward and inverse spectral coordinates,
including the one-element orbits. -/
theorem value_localEquiv {J C R : Type*} [DecidableEq J] [LinearOrder C] [CommRing R]
    (j : J) (half : R) (hh : 2 * half = 1) (inv : Bool) (f : SwapSpectrum.Row J C R)
    (a : SwapSpectrum.Address J C) :
    value inv half (direction (a j).1 (a j).2) (f a) (f (SwapSpectrum.swap j a)) =
      (if inv then (SwapSpectrum.localEquiv j half hh).symm f else SwapSpectrum.localEquiv j half hh f) a := by
  cases inv with
  | false =>
    change _ = (if (a j).1 = (a j).2 then (1, 0) else
      if (a j).1 < (a j).2 then (1, 1) else (-1, 1) : R × R).1 * f a +
      (if (a j).1 = (a j).2 then (1, 0) else
      if (a j).1 < (a j).2 then (1, 1) else (-1, 1) : R × R).2 * f _
    rcases lt_trichotomy (a j).1 (a j).2 with h | h | h <;>
      simp [direction, value, h, ne_of_lt, ne_of_gt, not_lt_of_gt]
  | true =>
    change _ = (if (a j).1 = (a j).2 then (1, 0) else
      if (a j).1 < (a j).2 then (half, half) else (-half, half) : R × R).1 * f a +
      (if (a j).1 = (a j).2 then (1, 0) else
      if (a j).1 < (a j).2 then (half, half) else (-half, half) : R × R).2 * f _
    rcases lt_trichotomy (a j).1 (a j).2 with h | h | h <;>
      simp [direction, value, h, ne_of_lt, ne_of_gt, not_lt_of_gt]

/-- Applying the forward pass in the original order implements the common spectral transform. -/
theorem forward_passes {J C R : Type*} [DecidableEq J] [LinearOrder C] [CommRing R]
    (half : R) (hh : 2 * half = 1) (fields : List J) (f : SwapSpectrum.Row J C R) :
    passes false half fields f = SwapSpectrum.spectrum fields half hh f := by
  induction fields generalizing f with
  | nil => rfl
  | cons j js ih =>
    change passes false half js _ = _
    rw [ih]
    exact congrArg (SwapSpectrum.spectrum js half hh) (funext (fun a => value_localEquiv j half hh false f a))

/-- Reversing the field order implements the inverse on the same number of calls. -/
theorem inverse_passes {J C R : Type*} [DecidableEq J] [LinearOrder C] [CommRing R]
    (half : R) (hh : 2 * half = 1) (fields : List J) (f : SwapSpectrum.Row J C R) :
    passes true half fields.reverse f = (SwapSpectrum.spectrum fields half hh).symm f := by
  induction fields with
  | nil => rfl
  | cons j js ih =>
    simp only [passes, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    exact funext fun a => value_localEquiv j half hh true _ a

end InterchangeSpectralStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_outside _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_slot _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The recursive request of a spectral coordinate pass

A view of the two chosen fields exposes the ordinary two-field input to the
recursive interchange. Its prefix, gap and suffix are computed from the parent
header, while the view preserves the byte order of the original row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralRequest

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress

variable {I J : Type} [DecidableEq J] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) (j : J)

variable {R : Type} [CommRing R]

private theorem key_swap {b f : ℕ} [NeZero b] {P G B : Dims.Tape} (p : Pin P) (g : Pin G) (s : Pin B)
    (a : SwapSpectrum.Address J (Fin (b^f))) (j : J) :
    key p g s (SwapSpectrum.swap j a) = swapAt j (key p g s a) := by
  simp only [key, swapAt, Prod.mk.injEq, true_and, and_true]
  constructor
  · funext k
    by_cases h : k = j
    · subst k; simp
    · simp [SwapSpectrum.swap_other h, Function.update_of_ne h]
  · funext k
    by_cases h : k = j
    · subst k; simp
    · simp [SwapSpectrum.swap_other h, Function.update_of_ne h]

private theorem advance_key {b f : ℕ} [NeZero b] {P G B : Dims.Tape} (p : Pin P) (g : Pin G) (s : Pin B)
    (inverse : Bool) (half : R) (x : Keys P G B J (Block b f) → R) (j : J)
    (a : SwapSpectrum.Address J (Fin (b^f))) :
    advance inverse half j x (key p g s a) =
      InterchangeSpectralStep.value inverse half (InterchangeSpectralStep.direction (a j).1 (a j).2)
        (x (key p g s a)) (x (key p g s (SwapSpectrum.swap j a))) := by
  unfold advance
  rw [key_swap]
  congr 1
  simp only [key, number_rank_symm, InterchangeSpectralStep.direction, Fin.val_inj]
  rfl

/-- At each spectator the physical pass over a field list agrees with the algebraic
sum/difference transform on its numerical address cube. -/
theorem passes_key {b f : ℕ} [NeZero b] {P G B : Dims.Tape} (p : Pin P) (g : Pin G) (s : Pin B)
    (inverse : Bool) (half : R) (fields : List J) (x : Keys P G B J (Block b f) → R) :
    (fields.foldl (fun v j => advance inverse half j v) x) ∘ key p g s =
      InterchangeSpectralStep.passes inverse half fields (x ∘ key p g s) := by
  induction fields generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons, InterchangeSpectralStep.passes] at *
    rw [ih]
    congr 1
    exact funext (advance_key p g s inverse half x j)

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCompiledPivot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.RectangleAtlas.Frame

open IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Adic
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  NearSquareRoot.InterchangeSlots InterchangeSpectralRequest Support

private theorem swapAt_twice {J T : Type} [DecidableEq J] {P G B : Tape}
    (j : J) (x : Keys P G B J T) : swapAt j (swapAt j x) = x := by
  rcases x with ⟨p,h,g,d,t⟩
  simp [swapAt]

private theorem chase_swapAt {b f : ℕ} [NeZero b] {P G B : Tape} {J : Type} [DecidableEq J]
    (j : J) (x : Keys P G B J (Block b f)) :
    Lag.fire f (chase x) (.pivot j j) = chase (swapAt j x) := by
  apply hear_all
  rintro ⟨_ | _, k⟩ <;> by_cases h : k = j <;> simp [Lag.fire,hear,place,chase,swapAt,h]

end Interchange.RectangleAtlas.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading and bounding the recursive interchange descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Staff

variable {I : Type} {b : ℕ}

/-- Cutting the fields of one request to expose its center stage preserves
the modulus bounds required to read its children's headers. -/
theorem admissible_center {a : Request b} (h t : ℕ) (hb : 2 ≤ b) (ok : Admissible a) :
    ∀ d ∈ InterchangeFrame.pre b h a.before ++ InterchangeFrame.gap b h t a.between ++
      InterchangeFrame.post b t a.after_, 2 ≤ d ∧ d ≤ b := by
  intro d hd
  simp only [InterchangeFrame.pre, InterchangeFrame.gap, InterchangeFrame.post, List.mem_append] at hd
  have spec : d ∈ a.before ∨ d ∈ a.between ∨ d ∈ a.after_ → 2 ≤ d ∧ d ≤ b :=
    fun e => ok d (by simpa only [List.mem_append, or_assoc] using e)
  have hf : d ∈ field b h → 2 ≤ d ∧ d ≤ b := ivory hb _
  have ht : d ∈ field b t → 2 ≤ d ∧ d ≤ b := ivory hb _
  tauto

theorem tail_lt (w : ℕ) {n : ℕ} (hn : 0 < n) : tail n w < n := Nat.mod_lt _ hn

variable (xs : I → Request b)

theorem lanes_pos {n w : ℕ} (hn : 0 < n) (hw : n < w) : 0 < lanes n w :=
  Nat.div_pos (by omega) hn

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePackedRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive requests over the same packed alphabet at every level -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeFrame
  NearSquareRoot.InterchangePayloadBank

variable {I F : Type} {b : ℕ}

/-- Replacing the occupied leading digit by its batch quotient produces
another bounded-radix spectator and preserves the recursive dimension bounds. -/
theorem packed_dimensions (hb : 2 ≤ b) (W : ℕ) (hW : 0 < W) (hl : W < b)
    (a : Request b) (n : ℕ) (h : Admissible a) :
    ∀ d ∈ (a.before ++ [BatchRows.groups b W]) ++
      gap b 1 (tail n a.width) a.between ++ post b (tail n a.width) a.after_,
      2 ≤ d ∧ d ≤ b := by
  have ok := admissible_center 1 (tail n a.width) hb h
  have group := BatchFrame.groups_bounds hW hl
  intro d hd
  simp only [List.mem_append,List.mem_singleton] at hd
  rcases hd with ((hp|rfl)|hg)|hz
  · exact ok d (by simp [pre,hp])
  · exact group
  · exact ok d (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (by simpa only [gap,List.mem_append] using hg)))))
  · exact ok d (by simp [hz])

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCarve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed three-ruler carve and its header-free flattening machine

Both scans treat each record as an arbitrary tree. The input and output
represent the same sequence of records with different list boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankCarve

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Thin Space InterchangeSpace

private theorem list_boundaries {X : Type} [Codec X] (l : List (List X)) :
    size l = size l.flatten+2*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have cat := costSum_le_length_size (x++l.flatten)
    rw [List.length_append,costSum_cat] at cat
    have a := costSum_le_length_size x
    have b := costSum_le_length_size l.flatten
    simp only [size_cons,List.flatten_cons,List.length_cons]
    omega

private theorem two_boundaries {A D : Type} (p : Series A) (d : Series D) (v : A × D → Tree) :
    (stripe p fun i => stripe d fun j => v (i,j)).count =
      (stripe (p.cart d) v).count+2*p.count := by
  let l := p.tab fun i => d.tab fun j => v (i,j)
  have e : (stripe p fun i => stripe d fun j => v (i,j)) = send l := by
    simp_rw [stripe_eq]
    simp only [l,Series.tab,← Task.forest_send,Task.forest_map]
    rfl
  rw [e,cart_eq]
  change size l = size l.flatten+2*p.count
  simpa only [l,Series.card] using list_boundaries l

/-- Every new subgroup contributes one cons node and one list terminator. -/
theorem nested_count {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (v : (A × D) × T → Tree) :
    (stripe p fun i => stripe d fun j => stripe t fun k => v ((i,j),k)).count =
      (stripe ((p.cart d).cart t) v).count+2*(p.count*d.count)+2*p.count := by
  rw [two_boundaries p d (fun z => stripe t fun k => v (z,k)),two_boundaries (p.cart d) t v,
    Series.count_cart]

private theorem record_count {A : Type} (s : Series A) (v : A → Tree) : s.count ≤ (stripe s v).count := by
  rw [stripe_simple,Task.forest_count]
  change s.count ≤ s.count+_+1
  omega

theorem nested_le_flat {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hd : 0 < d.count) (ht : 0 < t.count) (v : (A × D) × T → Tree) :
    (stripe p fun i => stripe d fun j => stripe t fun k => v ((i,j),k)).count ≤
      5*(stripe ((p.cart d).cart t) v).count := by
  rw [nested_count]
  have volume := record_count ((p.cart d).cart t) v
  simp only [Series.count_cart] at volume
  have mid := Nat.le_mul_of_pos_right p.count hd
  have last := Nat.le_mul_of_pos_right (p.count*d.count) ht
  omega

end InterchangeROMBankCarve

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

/-- The witnessed P192 program for a finite field selection, with bounded
execution on top of any pre-existing deck. -/
theorem finite_cell_bounded {K : Type} [DecidableEq K] (s : Series K) (v : K → Tree)
    (k : K) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (cellCommand (s.explore.idxOf k)) (pile 0 (stripe s v) r)
      (pile 0 (v k) r) (90 * (stripe s v).count)
      (base + 91 * (stripe s v).count) (90 * (stripe s v).count) := by
  have h := cell_fits v s.explore _ k (List.getElem?_idxOf (s.complete k)) env r
  rw [stripe_simple]
  refine BoundedFits.of_fits h (fun i => ?_) le_rfl
  have hx := hr.pile 0 (Task.forest v s.explore) i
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

end InterchangeROM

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric row selections on occupied center blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space
  NearSquareRoot.GeneratorSyntax

private theorem at_most {X : Type} (s : Series X) (v : X → Tree) (x : X) :
    (v x).count ≤ (stripe s v).count := by
  rw [stripe_simple]
  exact count_le_forest v (s.complete x)

private theorem costSum_const {X : Type} (l : List X) (c : ℕ) :
    costSum (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [costSum_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sum_amount {X : Type} (v w : X → Tree) (l : List X) :
    costSum (fun x => amount (v x) (w x)) l ≤ amount (Task.forest v l) (Task.forest w l) := by
  induction l with
  | nil => simp [amount,Tree.count]
  | cons a l ih =>
    simp only [costSum_cons, Task.forest_cons, Tree.count, amount] at *
    omega

theorem map_run {A : Type} (s : Series A) (x y : A → Tree) {t k : ℕ} {op : Cmd}
    (h : ∀ a, Run op t k (x a) (y a)) :
    Run (mapCommand op) (t+110) (k+50) (stripe s x) (stripe s y) := by
  let V := amount (stripe s x) (stripe s y)
  have hs (a : A) : amount (x a) (y a) ≤ V := by
    dsimp [V,amount]
    exact Nat.add_le_add_right (Nat.add_le_add (at_most s x a) (at_most s y a)) _
  intro env r base hr
  have cmd := map_bounded s.explore x y op (fun a => t * amount (x a) (y a)) (k*V)
    (fun a E d b hb => (h a E d b hb).mono le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_left k (hs a)) _)
      (Nat.mul_le_mul_left k (hs a))) env r base hr
  simp only [← stripe_simple, costSum_mul] at cmd
  have ht := Nat.mul_le_mul_left t (sum_amount x y s.explore)
  simp only [← stripe_simple] at ht
  apply cmd.mono
  · change _ ≤ (t+110)*V
    dsimp only [V,amount] at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at ht ⊢
    omega
  · dsimp only [mapSpace,V,amount]
    rw [Nat.add_mul]
    omega
  · dsimp only [mapSpace,V,amount]
    rw [Nat.add_mul]
    omega

theorem series_run {A : Type} (s : Series A) (op : A → Cmd) (x : Tree) (y : A → Tree)
    {t k : ℕ} (h : ∀ a, Run (op a) t k x (y a)) :
    Run (seriesCommand op s.explore) ((s.count+1)*(t+100)) (k+70) x (stripe s y) := by
  let V := amount x (stripe s y)
  have hs (a : A) : amount x (y a) ≤ V :=
    Nat.add_le_add_right (Nat.add_le_add_left (at_most s y a) _) _
  intro env r base hr
  have cmd := series_bounded_at op x y (fun _ => t*V) (k*V) (k*V) env
    (fun a d b hb => (h a env d b hb).mono (Nat.mul_le_mul_left t (hs a))
      (Nat.add_le_add_left (Nat.mul_le_mul_left k (hs a)) _) (Nat.mul_le_mul_left k (hs a)))
    s.explore r base hr
  simp only [← stripe_simple, seriesClock, costSum_const] at cmd
  apply cmd.mono
  · change s.count*(45*x.count + t*V + 7) + 60*x.count + 10 ≤ (s.count+1)*(t+100)*V
    rw [Nat.mul_assoc, Nat.add_mul]
    rw [Nat.one_mul]
    have hl : 45*x.count + t*V + 7 ≤ (t+100)*V := by
      rw [Nat.add_mul]
      dsimp only [V,amount]
      omega
    have hr' : 60*x.count + 10 ≤ (t+100)*V := by
      rw [Nat.add_mul]
      dsimp only [V,amount]
      omega
    simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.mul_le_mul_left s.count hl) hr'
  · dsimp only [V,amount]
    rw [Nat.add_mul]
    omega
  · dsimp only [V,amount]
    rw [Nat.add_mul]
    omega

private theorem fin_lanes (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp

theorem numeric_series {n : ℕ} (op : ℕ → Cmd) (x : Tree) (y : Fin n → Tree)
    {t k : ℕ} (h : ∀ a : Fin n, Run (op a.val) t k x (y a)) :
    Run (seriesCommand op (List.range n)) ((n+1)*(t+100)) (k+70) x (stripe (Series.natural n) y) := by
  rw [← fin_lanes n, InterchangeROM.series_map]
  have c := series_run (Series.natural n) (fun a : Fin n => op a.val) x y h
  simpa only [Series.count_natural, show (Series.natural n).explore = List.finRange n from rfl,
    Function.comp_def] using c

theorem numeric_cell {n : ℕ} (a : Fin n) (v : Fin n → Tree) :
    Run (cellCommand a.val) 90 91 (stripe (Series.natural n) v) (v a) := by
  intro env r base hr
  have h := finite_cell_bounded (Series.natural n) v a env r base hr
  change BoundedFits _ (cellCommand ((List.finRange n).idxOf a)) _ _ _ _ _ at h
  rw [List.idxOf_finRange] at h
  apply h.mono <;> dsimp [amount] <;> omega

theorem pad_run {P : Type} (p : Series P) {b W : ℕ} (hb : 0 < b) (v : P → Fin b → Tree) :
    Run (pad b W) ((W+1)*((BatchRows.groups b W+1)*190+210)) 281
      (stripe p (fun x => stripe (Series.natural b) (v x)))
      (stripe (Series.natural W) (packed p hb v)) := by
  apply numeric_series
  intro u
  apply map_run
  intro x
  apply numeric_series
  intro j
  exact numeric_cell (BatchRows.select hb u j) (v x)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing bounded bank transformations on actual tree buffers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
open InterchangeROMBankCarve

theorem Run.join {c d : Cmd} {t s u k B : ℕ} {x y z : Tree}
    (h : Run c t s x y) (g : Run d u k y z) (hm : y.count ≤ B*amount x z) :
    Run (c.join d) (chainCoeff t u B) (chainCoeff s k B) x z := by
  let V := amount x z
  let N := (B+1)*V
  have vpos : 0 < V := by dsimp [V,amount]; omega
  have npos : 0 < N := Nat.mul_pos (Nat.succ_pos _) vpos
  have left : amount x y ≤ N := by
    change y.count ≤ B*V at hm
    dsimp only [N]; rw [Nat.add_mul,Nat.one_mul]; dsimp only [amount,V] at *; omega
  have right : amount y z ≤ N := by
    change y.count ≤ B*V at hm
    dsimp only [N]; rw [Nat.add_mul,Nat.one_mul]; dsimp only [amount,V] at *; omega
  have sum (a b : ℕ) : a*amount x y + b*amount y z + 2 ≤ chainCoeff a b B * V := by
    calc
      _ ≤ a*N + b*N + 2*N := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left a left) (Nat.mul_le_mul_left b right)) (by omega)
      _ = _ := by dsimp only [N,chainCoeff] <;> ring
  intro env r base hr
  have cap := sum s k
  have first := (h env r base hr).mono le_rfl
    (show base+s*amount x y ≤ base+chainCoeff s k B*V by omega) le_rfl
  have last := (g env r base hr).mono le_rfl
    (show base+k*amount y z ≤ base+chainCoeff s k B*V by omega)
    (show k*amount y z ≤ chainCoeff s k B*V by omega)
  exact (first.join last (by omega)).mono (sum t u) le_rfl le_rfl

theorem stripe_counts_le {A : Type} (p : Series A) (v w : A → Tree) {m : ℕ} (hm : 0 < m)
    (hw : ∀ a, (v a).count ≤ m*(w a).count) : (stripe p v).count ≤ m*(stripe p w).count := by
  simp only [stripe_simple]
  induction p.explore with
  | nil => simp only [Task.forest_nil,Tree.count,Nat.mul_one]; omega
  | cons a l ih =>
    simp only [Task.forest_cons,Tree.count,Nat.mul_add,Nat.mul_one]
    have := hw a
    omega

theorem stripe_entry_le {A : Type} (p : Series A) (v : A → Tree) (a : A) :
    (v a).count ≤ (stripe p v).count := by
  rw [stripe_simple]
  exact LoomRegisters.count_le_forest v (p.complete a)

theorem carve_run {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp : 0 < p.count) (hd : 0 < d.count) (ht : 0 < t.count) (v : (A×D)×T → Tree) :
    Run carveCommand carveCoeff carveCoeff ((ruler p d t).fork (flat p d t v)) (nested p d t v) := by
  intro env r base hr
  have c := carve_bounded.choose_spec p d t hp hd ht v env r base hr
  have pos := (nested p d t v).count_pos
  have h := Nat.mul_le_mul_left carveCoeff (show ((ruler p d t).fork (flat p d t v)).count+2 ≤
    amount ((ruler p d t).fork (flat p d t v)) (nested p d t v) by dsimp only [amount]; omega)
  exact c.mono h (Nat.add_le_add_left h _) h

theorem flatten_run {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp : 0 < p.count) (hd : 0 < d.count) (ht : 0 < t.count) (v : (A×D)×T → Tree) :
    Run flattenCommand flattenCoeff flattenCoeff (nested p d t v) (flat p d t v) := by
  intro env r base hr
  have c := flatten_bounded.choose_spec p d t hp hd ht v env r base hr
  have pos := (flat p d t v).count_pos
  have h := Nat.mul_le_mul_left flattenCoeff (show (nested p d t v).count+2 ≤
    amount (nested p d t v) (flat p d t v) by dsimp only [amount]; omega)
  exact c.mono h (Nat.add_le_add_left h _) h

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralFibre
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting physical spectral sweeps to the main fields

The selected main pairs are embedded in the complete P192 address, with the
reserve pairs and outer tape positions fixed. A forward sweep, or a reversed
inverse sweep, agrees on each such fibre with the spectral map of the main cube.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeSpectralFibre

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress SwapSpectrum

section Payload

open Interchange StageRoute

variable {X A D L Q U H : Type} {r : U → Rectangle L} {I J : H → L}

theorem withPayload_pull (g : Layout r Q X) (k : A → X) (d : D) (sw : Q → A → A)
    (h : ∀ j v a, (g.S j v).symm (g.T j v (k a)) = k (sw j a))
    (j : Q) (v : L) (a : A) :
    ((withPayload D g).S j v).symm ((withPayload D g).T j v (withPayloadKey k d a)) =
      withPayloadKey k d (sw j a) :=
  Prod.ext (h j v a) rfl

theorem lift_key {R : Type} (F : (X → R) → X → R) (T : (A → R) → A → R) (k : A → X)
    (h : ∀ x, F x ∘ k = T (x ∘ k)) (d : D) (x : X × D → R) :
    lift F x ∘ withPayloadKey k d = T (x ∘ withPayloadKey k d) :=
  h (fun y => x (y,d))

end Payload

variable {J C R : Type} {m : ℕ} (slot : Fin m ↪ J)

variable [DecidableEq J]

theorem fill_swap (outside : Address J C) (a : Address (Fin m) C) (j : Fin m) :
    fill slot outside (swap j a) = swap (slot j) (fill slot outside a) := by
  funext k
  by_cases hk : k ∈ Set.range slot
  · obtain ⟨q,rfl⟩ := hk
    by_cases h : q = j
    · subst q; simp
    · simp [swap_other h, swap_other (fun he => h (slot.injective he))]
  · have h : k ≠ slot j := fun he => hk ⟨j,he.symm⟩
    simp [fill_outside slot outside _ hk, swap_other h]

variable [CommRing R]

private theorem passes_fill [LinearOrder C] (outside : Address J C)
    (inverse : Bool) (half : R) (fields : List (Fin m)) (x : Row J C R) :
    InterchangeSpectralStep.passes inverse half (fields.map slot) x ∘ fill slot outside =
      InterchangeSpectralStep.passes inverse half fields (x ∘ fill slot outside) := by
  induction fields generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, InterchangeSpectralStep.passes, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    funext a
    simp only [Function.comp_apply, fill_slot, fill_swap]

variable {b f : ℕ} [NeZero b] {P G B : Dims.Tape}
    (outside : Address J (Fin (b^f))) (p : Pin P) (g : Pin G) (s : Pin B)

theorem key_swap (a : Address (Fin m) (Fin (b^f))) (j : Fin m) :
    key slot outside p g s (swap j a) =
      InterchangeSpectralRequest.swapAt (slot j) (key slot outside p g s a) := by
  simp only [key, Function.comp_apply, fill_swap, InterchangeSpectralRequest.key,
    InterchangeSpectralRequest.swapAt, Prod.mk.injEq, true_and, and_true]
  constructor <;> funext k <;> by_cases h : k = slot j
  all_goals first | subst k; simp | simp [swap_other h, Function.update_of_ne h]

omit [DecidableEq J] in
theorem key_self (k : Keys P G B J (Block b f)) :
    key slot (numerical k) k.1 k.2.2.1 k.2.2.2.2 (numerical k ∘ slot) = k := by
  have h : fill slot (numerical k) (numerical k ∘ slot) = numerical k := by
    funext j
    by_cases hj : j ∈ Set.range slot
    · obtain ⟨t,rfl⟩ := hj
      simp
    · exact fill_outside slot _ _ hj
  rcases k with ⟨p,u,g,v,s⟩
  simp only [key, Function.comp_apply, h, InterchangeSpectralRequest.key, numerical,
    Equiv.symm_apply_apply]

theorem key_swapAll (a : Address (Fin m) (Fin (b^f))) :
    key slot outside p g s (SwapRepair.swapAll a) = swapMain slot (key slot outside p g s a) := by
  classical
  simp only [swapMain, key, Function.comp_apply, InterchangeSpectralRequest.key,
    Prod.mk.injEq, true_and, and_true]
  constructor <;> funext j <;> by_cases hj : j ∈ Set.range slot
  all_goals first
    | obtain ⟨i,rfl⟩ := hj; simp [SwapRepair.swapAll]
    | simp [hj]

theorem forward_key (half : R) (hh : 2 * half = 1) (fields : List (Fin m))
    (x : Keys P G B J (Block b f) → R) :
    ((fields.map slot).foldl (fun v j => InterchangeSpectralRequest.advance false half j v) x) ∘
        key slot outside p g s =
      spectrum fields half hh (x ∘ key slot outside p g s) := by
  unfold key
  rw [← Function.comp_assoc, InterchangeSpectralRequest.passes_key, passes_fill,
    InterchangeSpectralStep.forward_passes half hh]
  rfl

theorem inverse_key (half : R) (hh : 2 * half = 1) (fields : List (Fin m))
    (x : Keys P G B J (Block b f) → R) :
    ((fields.map slot).reverse.foldl (fun v j => InterchangeSpectralRequest.advance true half j v) x) ∘
        key slot outside p g s =
      (spectrum fields half hh).symm (x ∘ key slot outside p g s) := by
  unfold key
  rw [← Function.comp_assoc, InterchangeSpectralRequest.passes_key, ← List.map_reverse, passes_fill,
    InterchangeSpectralStep.inverse_passes half hh]
  rfl

end InterchangeSpectralFibre

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite-control kernel for splitting a recursive request header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

attribute [local fun_prop] Easy.append

attribute [local fun_prop] glue

/-- The encoded split uses the exact three P192 native request layouts. -/
theorem split_header (b n : ℕ) (a : Request b) :
    split ((tally b,tally n),header a.width a.before a.between a.after_) =
      (header 1 a.before (Request.headAfter n a ++ a.between) (Request.headAfter n a ++ a.after_),
       header (Request.tail n a.width) (a.before ++ Request.tailBefore n a)
         (a.between ++ Request.tailBefore n a) a.after_,
       header (Request.lanes n a.width) (a.before ++ [b])
         (InterchangeFrame.gap b 1 (Request.tail n a.width) a.between)
         (InterchangeFrame.post b (Request.tail n a.width) a.after_)) := by
  have remain : remaining ((tally b,tally n),header a.width a.before a.between a.after_) =
      tally (a.width-1) := by simp [remaining,header,cutLists,tally,List.drop_replicate]
  let x : Input := ((tally b,tally n),header a.width a.before a.between a.after_)
  have div : division x = (tally (Request.lanes n a.width),tally (Request.tail n a.width)) := by
    change quot (remaining x,tally n) = _
    rw [show remaining x = tally (a.width-1) from remain]
    apply quot_r
  have mid : middle x = shape (Rack (field b (Request.lanes n a.width)) n) := by
    change copies (tally n,(division x).1.map fun _ => tally b) = _
    rw [div,shape_field,copy_shape]
  have last : lastWord x = shape (field b (Request.tail n a.width)) := by
    change (division x).2.map (fun _ => tally b) = _
    rw [div,shape_field]
  change split x = _
  simp only [split, mid, last, div]
  dsimp only [x,header]
  simp [Request.headAfter,Request.tailBefore,InterchangeFrame.gap,InterchangeFrame.post,shape,field]

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMExpose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leading and trailing endpoint requests for the parameter-uniform frame prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMExpose

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeFrame

variable (i : Input)

theorem header_tree :
    (leadRequest i).header = send (InterchangeROMFrame.split (template i)).1 ∧
    (tailRequest i).header = send (InterchangeROMFrame.split (template i)).2.1 ∧
    centerHeader i = (InterchangeROMFrame.split (template i)).2.2 := by
  rw [template, InterchangeROMFrame.split_header]
  simp [centerHeader,leadRequest,tailRequest,Request.header,InterchangeROMAddress.header,f,rem,pre,field]

theorem header_budget : ∃ e C : ℕ, ∀ i : Input,
    size (descriptor (leadRequest i)) + size (descriptor (tailRequest i)) + size (centerHeader i) ≤
      C * (size (template i) + 1) ^ e := by
  let x (i : Input) := size (template i)
  have radixBound : Dom x (fun i => size (tally i.b)) := by
    apply (Dom.base x).mono
    intro i
    dsimp only [x, template, size_prod]
    omega
  have splitBound : Dom x (fun i => size (InterchangeROMFrame.split (template i))) :=
    InterchangeROMFrame.split_poly.length.map template
  apply ((radixBound.add radixBound).add splitBound).mono
  intro i
  obtain ⟨h1,h2,h3⟩ := header_tree i
  have a := congrArg Tree.count h1
  have b := congrArg Tree.count h2
  let z := InterchangeROMFrame.split (template i)
  change (leadRequest i).header.count = size z.1 at a
  change (tailRequest i).header.count = size z.2.1 at b
  change centerHeader i = z.2.2 at h3
  change size (tally i.b) + (leadRequest i).header.count + 1 +
    (size (tally i.b) + (tailRequest i).header.count + 1) + size (centerHeader i) ≤
    size (tally i.b) + size (tally i.b) + (size z.1 + (size z.2.1 + size z.2.2 + 1) + 1)
  rw [a,b,h3]
  omega

end InterchangeROMExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalPark
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parking ground repair rows on the P192 deck

One fixed command peels a row off the bank under its common header. A
compiled sequence saves a prefix on register one, runs the active operation
on the suffix and reinstates the prefix in its original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM.Parking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

private theorem below_fits (h u v : Tree) (c : Cmd) (t : ℕ) (env : Env) (r s : Deck)
    (run : Fits env c (pile 0 u (pile 2 h r)) (pile 0 v (pile 2 h s)) t) :
    Fits env (below c) (pile 0 (.fork h u) r) (pile 0 (.fork h v) s) (84*h.count+t+11) := by
  have a := fits_move (i:=0) (u:=3) (j:=2) (by decide) (by decide) h env (pile 0 u r)
  have b := fits_move (i:=2) (u:=3) (j:=0) (by decide) (by decide) h env (pile 0 v s)
  rw [pile_comm 2 _ _ 0 _ (by decide)] at a b
  exact (fits_pair (a.join (run.join (b.join (fits_pack _ _ _ _ _))))).mono (by omega)

private theorem save_fits (h y : Tree) (xs : List Tree) (env : Env) (r : Deck) :
    Fits env save (pile 0 (packet h (y::xs)) r) (pile 0 (packet h xs) (pile 1 y r))
      (84*h.count + (42*y.count+4) + 11) := by
  apply below_fits
  have a := fits_move (i:=0) (j:=1) (u:=3) (by decide) (by decide) y env
    (pile 0 (Task.forest id xs) (pile 2 h r))
  rw [pile_comm 1 _ _ 0 _ (by decide),pile_comm 1 _ _ 2 _ (by decide)] at a
  exact fits_pair a

private theorem restore_fits (h y : Tree) (xs : List Tree) (env : Env) (r : Deck) :
    Fits env restore (pile 0 (packet h xs) (pile 1 y r)) (pile 0 (packet h (y::xs)) r)
      (84*h.count + (42*y.count+3) + 11) := by
  apply below_fits
  have a := fits_move (i:=1) (j:=0) (u:=3) (by decide) (by decide) y env
    (pile 0 (Task.forest id xs) (pile 2 h r))
  rw [pile_comm 1 _ _ 0 _ (by decide),pile_comm 1 _ _ 2 _ (by decide)] at a
  exact a.join (fits_pack _ _ _ _ _)

set_option maxRecDepth 8192 in
private theorem prefix_bounded (ys xs zs : List Tree) (h : Tree) (c : Cmd) (env : Env) (t S D V : ℕ)
    (run : ∀ r base, DeckCap base r → BoundedFits env c (pile 0 (packet h xs) r)
      (pile 0 (packet h zs) r) t (base+S) D)
    (hi : (packet h (ys++xs)).count ≤ V) (ho : (packet h (ys++zs)).count ≤ V)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let cost := ys.length * (256*(V+1))
    BoundedFits env (parkPrefix ys.length c) (pile 0 (packet h (ys++xs)) r)
      (pile 0 (packet h (ys++zs)) r) (t+cost) (base+S+256*(V+1)) (D+256*(V+1)) := by
  induction ys generalizing V r base with
  | nil =>
    simpa [parkPrefix] using (run r base hr).mono le_rfl
      (show _ ≤ base+S+256*(V+1) by omega) (show _ ≤ D+256*(V+1) by omega)
  | cons y ys ih =>
    let K := 256*(V+1)
    let n := ys.length*K
    let cap := base+S+K
    let ret := D+K
    change BoundedFits env (save.join ((parkPrefix ys.length c).join restore))
      (pile 0 (packet h (y::(ys++xs))) r) (pile 0 (packet h (y::(ys++zs))) r)
      (t+((ys.length+1)*K)) cap ret
    rw [Nat.add_mul,Nat.one_mul]
    let V₀ := V-(y.count+1)
    have ci : (packet h (ys++xs)).count ≤ V₀ := by
      dsimp only [V₀]
      simp only [List.cons_append,packet,Tree.count,Task.forest_cons,id_eq] at hi ⊢
      omega
    have co : (packet h (ys++zs)).count ≤ V₀ := by
      dsimp only [V₀]
      simp only [List.cons_append,packet,Tree.count,Task.forest_cons,id_eq] at ho ⊢
      omega
    have hy : h.count + y.count ≤ V := by
      simp only [List.cons_append,packet,Tree.count,Task.forest_cons,id_eq] at hi
      omega
    change (packet h (y::(ys++xs))).count ≤ V at hi
    have a := save_fits h y (ys++xs) env r
    have b := restore_fits h y (ys++zs) env r
    have h₁ := BoundedFits.of_fits a (cap:=cap) (depth:=ret-1)
      (fun i => by have := hr.pile 0 (packet h (y::(ys++xs))) i
                   dsimp only [cap,K]; omega) (by dsimp only [ret,K]; omega)
    have h₃ := BoundedFits.of_fits b (cap:=cap) (depth:=ret)
      (fun i => by have := ((hr.pile 1 y).pile 0 (packet h (ys++zs))) i
                   dsimp only [cap,K]; omega) (by dsimp only [ret,K]; omega)
    have h₂ := ih V₀ ci co (pile 1 y r) (base+y.count) (hr.pile 1 y)
    let K₀ := 256*(V₀+1)
    change BoundedFits env _ _ _ (t+ys.length*K₀) (base+y.count+S+K₀) (D+K₀) at h₂
    have hroom : V = V₀ + (y.count+1) := by
      have := h.count_pos
      dsimp only [V₀]
      omega
    have spread : K = K₀ + 256*(y.count+1) := by
      change 256*(V+1) = 256*(V₀+1)+256*(y.count+1)
      nth_rw 1 [hroom]
      ring
    have leK : K₀ ≤ K := by omega
    have ltK : K₀+1 ≤ K := by omega
    have times : ys.length*K₀ ≤ n := Nat.mul_le_mul_left ys.length leK
    have middle := h₂.mono le_rfl (show _ ≤ cap by change base+y.count+S+K₀ ≤ base+S+K; omega) le_rfl
    have u := h₁.join (middle.join h₃ (by change D+K₀+1 ≤ D+K; omega)) (by dsimp only [ret,K]; omega)
    exact u.mono (by change _ ≤ t+(n+K); dsimp only [K]; omega) le_rfl le_rfl

/-- The register and return-stack overhead is linear in the packet volume
with a constant independent of the number of parked rows. -/
theorem parkPrefix_linear (ys xs zs : List Tree) (h : Tree) (c : Cmd) (env : Env) (t S D : ℕ)
    (run : ∀ r base, DeckCap base r → BoundedFits env c (pile 0 (packet h xs) r)
      (pile 0 (packet h zs) r) t (base+S) D) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let v := max (packet h (ys++xs)).count (packet h (ys++zs)).count
    let cost := 256*(v+1)
    BoundedFits env (parkPrefix ys.length c) (pile 0 (packet h (ys++xs)) r)
      (pile 0 (packet h (ys++zs)) r) (t+ys.length*cost) (base+S+cost) (D+cost) :=
  prefix_bounded ys xs zs h c env t S D _ run (le_max_left _ _) (le_max_right _ _) r base hr

open GeneratorSyntax

end InterchangeROM.Parking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairApply
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_outside _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.fill_slot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary-coordinate execution of a ground-ring repair table

The pencil reads the original records and a singly swapped copy for each
field. Only the two blocks of check rows undergo the spectral conversion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair

open Matrix NearSquareRoot.SwapSpectrum
open _root_.OAI.Computability.NearSquareRoot.SwapRepair (swapFold)

variable {R I J : Type} [CommRing R] {m : ℕ} {C : Type*}

variable [LinearOrder C]

private theorem charSign_address (a : Address (Fin m) C) (j : Fin m) :
    charSign (R := R) (addressSign a j) = sign j a := by simp [charSign, addressSign, sign]

private theorem observe_mix {U V : Type} [Fintype U] (M : Matrix V U R) (x : U → Stream m C R)
    (half : R) (hh : 2 * half = 1) (a : Address (Fin m) C) :
    observe half hh a (mix M x) = M *ᵥ observe half hh a x := by
  funext i
  simp [observe, mix, mulVec, dotProduct, Finset.sum_apply]

private theorem observe_swap {U : Type} (x : U → Stream m C R) (j : Fin m)
    (half : R) (hh : 2 * half = 1) (a : Address (Fin m) C) :
    observe half hh a (fun i => swapRow j (x i)) = (charSign (addressSign a j) : R) • observe half hh a x := by
  funext i
  rw [charSign_address]
  exact congrFun (spectrum_diagonal (List.finRange m) half hh (List.nodup_finRange m)
    (List.mem_finRange j) (x i)) a

variable [Fintype I]

theorem observe_pencil (t : Spec R I J m) (x : I → Stream m C R)
    (half : R) (hh : 2 * half = 1) (a : Address (Fin m) C) :
    observe half hh a (pencil t x) = onSign t (addressSign a) *ᵥ observe half hh a x := by
  simp only [pencil, onSign, map_add, map_sum, observe_mix, observe_swap,
    add_mulVec, sum_mulVec, mulVec_smul, smul_mulVec]

variable [DecidableEq I]

theorem observe_power (t : Spec R I J m) (n : ℕ) (x : I → Stream m C R)
    (half : R) (hh : 2 * half = 1) (a : Address (Fin m) C) :
    observe half hh a ((pencil t)^[n] x) =
      (onSign t (addressSign a)) ^ n *ᵥ observe half hh a x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', observe_pencil, ih, pow_succ', mulVec_mulVec]

variable [Fintype J]

omit [Fintype I] [DecidableEq I] in
private theorem observe_correction (t : Spec R I J m) (half : R) (hh : 2 * half = 1) (out : Bool)
    (x y : J → Stream m C R) (a : Address (Fin m) C) :
    observe half hh a (correction t half hh out x y) =
      t.correct (addressSign a) out false *ᵥ observe half hh a x +
      t.correct (addressSign a) out true *ᵥ observe half hh a y := by
  funext i
  simp [observe, correction]

theorem observe_run (t : Spec R I J m) (order : ℕ) (half : R) (hh : 2 * half = 1)
    (x : I → Stream m C R) (a : Address (Fin m) C) :
    observe half hh a (run t order half hh x) = runSign t (addressSign a) order half (observe half hh a x) := by
  simp only [run, runSign, map_add, map_sub, map_smul, observe_power, observe_mix, observe_correction]

private theorem changeBasis_swapAll (f : Stream m C R) (half : R) (hh : 2 * half = 1)
    (a : Address (Fin m) C) :
    changeBasis half hh (fun u => f (SwapRepair.swapAll u)) a =
      signProduct (addressSign a) * changeBasis half hh f a := by
  let S := changeBasis (m := m) (C := C) half hh
  have hf : ∀ js : List (Fin m), S (js.foldr swapRow f) a =
      (js.map (fun j => (charSign (addressSign a j) : R))).prod * S f a := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.foldr_cons]
      have h := congrFun (spectrum_diagonal (List.finRange m) half hh (List.nodup_finRange m)
        (List.mem_finRange j) (js.foldr swapRow f)) a
      change S (swapRow j _) a = _ at h
      rw [h, ih, ← charSign_address]
      simp [mul_assoc]
  have ha : (List.finRange m).foldr swapRow f = fun u => f (SwapRepair.swapAll u) := by
    funext u
    change _ = f (fun i => (u i).swap)
    simpa only [List.mem_finRange, ite_true, if_true] using swapFold (List.finRange m) (List.nodup_finRange m) f u
  simpa only [ha, ← List.ofFn_eq_map, List.prod_ofFn, signProduct] using hf (List.finRange m)

/-- Every accepted matrix table swaps all fields on every row and every
ordered address alphabet, simultaneously for arbitrary independent data. -/
theorem run_correct [DecidableEq R] (t : Spec R I J m) (order : ℕ) (half : R) (hh : 2 * half = 1)
    (ht : accepts t order half = true) (x : I → Stream m C R) (i : I) (a : Address (Fin m) C) :
    run t order half hh x i a = x i (SwapRepair.swapAll a) := by
  apply congrFun (f := run t order half hh x i) (g := fun u => x i (SwapRepair.swapAll u)) _ a
  apply (changeBasis half hh).injective
  funext u
  have h := congrFun ((observe_run t order half hh x u).trans ((accepts_iff_rows t order half).mp ht _ _)) i
  exact h.trans (changeBasis_swapAll (x i) half hh u).symm

end InterchangeROMRepair

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouped rectangle routing for a serialized repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair

open Interchange Matrix StageScript SwapSpectrum

variable {R V U L B H Addr C : Type} [Field R] [Fintype V]
  [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] {m : ℕ}
variable (r : B → Rectangle L) (I J : H → L)

theorem stageBank_eval (t : Spec R V U m) (M : Matrix H H R)
    (hM : (rectangleMatrix (K := R) r).submatrix id J * M *
        (rectangleMatrix r).submatrix I id = rectangleMatrix r)
    (g : StageRoute.Layout r (Fin m) Addr) (key : Address (Fin m) C → Addr)
    (hswap : ∀ j w a, (g.S j w).symm (g.T j w (key a)) = key (swap j a))
    (X : L → Addr → V → R) (w : L) :
    (fun i a => eval g.perm (stageBank r I J t M) X w (key a) i) =
      pencil t (fun i a => X w (key a) i) := by
  funext i a
  rw [stageBank, StageRoute.eval_stage I J g X M hM]
  simp only [pencil, mix, mixerMap, hswap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.mulVec, dotProduct, swapRow, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

theorem stageBank_iterate (t : Spec R V U m) (M : Matrix H H R)
    (hM : (rectangleMatrix (K := R) r).submatrix id J * M *
        (rectangleMatrix r).submatrix I id = rectangleMatrix r)
    (g : StageRoute.Layout r (Fin m) Addr) (key : Address (Fin m) C → Addr)
    (hswap : ∀ j w a, (g.S j w).symm (g.T j w (key a)) = key (swap j a))
    (X : L → Addr → V → R) (w : L) (order : ℕ) :
    (fun i a => (eval g.perm (stageBank r I J t M))^[order] X w (key a) i) =
      (pencil t)^[order] (fun i a => X w (key a) i) := by
  induction order with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [← ih]
    apply stageBank_eval r I J t M hM g key hswap

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected ground-field repair on a physical interchange layout

The large row bank stays in ground-field coordinates. The correction converts
only its two check blocks into spectral coordinates and converts the two output
blocks back. All four predictors use the same grouped rectangle program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace InterchangeROMRepair.Physical

open Interchange SwapSpectrum Matrix

variable {R L X U V C : Type} [Field R] [Fintype U] [Fintype V] {m : ℕ}

omit [Fintype U] in
private theorem gather_fibre (key : Address (Fin m) C → X) (w : L)
    (A : Matrix U V R) (x : Bank R L X V) :
    fibre key w (gather A x) = mix A (fibre key w x) := by
  funext i a
  simp [fibre,gather,mix,Matrix.mulVec,dotProduct,Finset.sum_apply]

theorem schedule_on_fibre [LinearOrder C] (t : Spec R V U m) (d : ℕ) (half : R) (hh : 2*half=1)
    (tag : X → Fin m → Bool) (fw bw : (X → R) → X → R) (P : Bank R L X V → Bank R L X V)
    (key : Address (Fin m) C → X) (w : L)
    (hp : ∀ x, fibre key w (P x) = (pencil t)^[d] (fibre key w x))
    (hf : ∀ v, fw v ∘ key = changeBasis half hh (v ∘ key))
    (hb : ∀ v, bw v ∘ key = (changeBasis half hh).symm (v ∘ key))
    (ht : ∀ a, tag (key a) = addressSign a) (x : Bank R L X V) :
    fibre key w (schedule t half tag fw bw P x) = run t d half hh (fibre key w x) := by
  have hc (out : Bool) (a b : Bank R L X U) :
      fibre key w (sweep bw (applyTag t tag out (sweep fw a) (sweep fw b))) =
        correction t half hh out (fibre key w a) (fibre key w b) := by
    funext u
    change bw _ ∘ key = (changeBasis half hh).symm _
    rw [hb]
    apply congrArg (changeBasis half hh).symm
    funext z
    have h (y : Bank R L X U) : sweep fw y w (key z) = observe half hh z (fibre key w y) :=
      funext fun i => congrFun (hf (fun a => y w a i)) z
    simp only [Function.comp_apply,applyTag,ht,h]
  let px := P x
  let px' := (pencil t)^[d] (fibre key w x)
  let a := gather t.extract px
  let b := gather t.extract x
  let v := sweep bw (applyTag t tag false (sweep fw a) (sweep fw b))
  let q := sweep bw (applyTag t tag true (sweep fw a) (sweep fw b))
  change fibre key w (px - half • (P (P px) - px) - P (gather t.restore v) + gather t.restore q) = _
  change fibre key w px - half • (fibre key w (P (P px)) - fibre key w px) -
    fibre key w (P (gather t.restore v)) + fibre key w (gather t.restore q) = _
  simp only [v,q,a,b,px,hp,gather_fibre,hc,run]

open IntegerMultiplication IntegerMultiplication.Port IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeSlots InterchangeSpectralFibre Support RectangleAtlas Interchange.StageScript

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalScript
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared finite bank script for selected ground-field repair

An instruction parks its first `k` rows and applies a leaf to the remaining bank.
A parked predictor or check row is read again at its original address. Only the
active suffix participates in a rectangle move or a spectral sweep.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open Matrix

theorem run_append {E : Type} (leaf : Leaf → List E → List E) (a b : List Step) (bank : List E) :
    runSteps leaf (a++b) bank = runSteps leaf b (runSteps leaf a bank) :=
  List.foldl_append

theorem active_step {E : Type} (leaf : Leaf → List E → List E) (b : Leaf) (ys xs : List E) :
    applyStep leaf (ys ++ xs) (ys.length,b) = ys ++ leaf b xs := by
  simp [applyStep]

theorem active_iterate {E A : Type} (leaf : Leaf → List E → List E) (b : Leaf) (enc : A → List E)
    (f : A → A) (h : ∀ x, leaf b (enc x) = enc (f x))
    (ys : List E) (k : ℕ) (x : A) :
    runSteps leaf (List.replicate k (ys.length,b)) (ys ++ enc x) = ys ++ enc (f^[k] x) := by
  induction k generalizing x with
  | zero => simp [runSteps]
  | succ k ih =>
    rw [List.replicate_succ]
    change runSteps leaf _ (applyStep leaf _ _) = _
    rw [active_step,h,ih,Function.iterate_succ_apply]

variable {E R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    {leaf : Leaf → List E → List E} {t : Spec R V U m} {half : R}
    {tag : X → Fin m → Bool} {fw bw : (X → R) → X → R}
    {advance : Bank R L X V → Bank R L X V}
    {wide : Bank R L X V → List E} {short : Bank R L X U → List E}

/-- The schedule reuses the first predictor for both the check projection and
the cubic term, then invokes the fourth predictor on the first restored block. -/
theorem run_steps (h : LeafSemantics leaf t half tag fw bw advance wide short)
    (n : ℕ) (hw : ∀ x, (wide x).length = n) (d : ℕ) (x : Bank R L X V) :
    runSteps leaf (steps n d) (wide x) =
      wide (schedule t half tag fw bw (advance^[d]) x) := by
  have rep {n' : ℕ} (u : List E) (l : u.length = n') (k : ℕ) (v : Bank R L X V) :
      (List.replicate k (n',.stage)).foldl (applyStep leaf) (u ++ wide v) = u ++ wide (advance^[k] v) := by
    subst n'
    exact active_iterate leaf .stage wide advance h.stage u k v
  have two (y z : Bank R L X V) : (wide y ++ wide z).length = 2*n := by simp [hw]; omega
  have three (y z w : Bank R L X V) : ((wide y ++ wide z) ++ wide w).length = 3*n := by simp [hw]; omega
  have bare (b : Leaf) (v : List E) : applyStep leaf v (0,b) = leaf b v := by simp [applyStep]
  have kept (b : Leaf) (y : Bank R L X V) (v : List E) :
      applyStep leaf (wide y ++ v) (n,b) = wide y ++ leaf b v := by
    rw [← hw y]; apply active_step
  simp only [steps,run_append]
  simp only [runSteps,List.foldl_cons,List.foldl_nil,bare,h.duplicate]
  rw [rep _ (hw x)]
  simp only [h.extract,kept,h.forward,h.correct,h.backward,h.restore]
  rw [rep _ (two _ _),h.copyCube,rep _ (three _ _ _),h.finish]
  simp only [schedule,two_mul,Function.iterate_add_apply]

theorem total_price (n d stage checks m : ℕ) :
    ((steps n d).map (price stage checks m)).sum = 4*d*stage + 4*checks*m := by
  simp [steps,price,List.sum_replicate]
  ring

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBounded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the ground repair script on P192 packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space InterchangeROM InterchangeROM.Parking

private theorem bounded_step {leaf dom charge prog h env} (hc : Realizes leaf dom charge prog h env)
    (s : Step) (xs : List Tree) (hlen : s.1 ≤ xs.length) (hd : dom s.2 (xs.drop s.1))
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let a := stageAllowance leaf charge h xs s
    BoundedFits env (parkPrefix s.1 (prog s.2)) (pile 0 (packet h xs) r)
      (pile 0 (packet h (applyStep leaf xs s)) r) a.time (base+a.cap) a.depth := by
  have a := parkPrefix_linear (xs.take s.1) (xs.drop s.1) (leaf s.2 (xs.drop s.1))
    h (prog s.2) env _ _ _ (hc s.2 _ hd) r base hr
  simpa only [List.take_append_drop, List.length_take_of_le hlen, stageAllowance, applyStep, Nat.add_assoc] using a

/-- Run the compiled list on its packet with arbitrary parked background
register contents and the caller's continuation environment. -/
theorem command_bounded {leaf dom charge prog h env} (hc : Realizes leaf dom charge prog h env)
    (ss : List Step) (xs : List Tree) (ok : Ready leaf dom ss xs) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let a := allowance leaf charge h ss xs
    BoundedFits env (command prog ss) (pile 0 (packet h xs) r)
      (pile 0 (packet h (runSteps leaf ss xs)) r) a.time (base+a.cap) a.depth := by
  induction ss generalizing xs with
  | nil => exact BoundedFits.pass (hr.pile 0 (packet h xs))
  | cons s ss ih =>
    let a := stageAllowance leaf charge h xs s
    let b := allowance leaf charge h ss (applyStep leaf xs s)
    change BoundedFits env _ _ _ (a.time+b.time+2) (base+max a.cap b.cap) (max (a.depth+1) b.depth)
    have first := bounded_step hc s xs ok.1 ok.2.1 r base hr
    have rest := ih _ ok.2.2
    have c₁ : base+a.cap ≤ base+max a.cap b.cap := Nat.add_le_add_left (le_max_left ..) _
    have c₂ : base+b.cap ≤ base+max a.cap b.cap := Nat.add_le_add_left (le_max_right ..) _
    exact (first.mono le_rfl c₁ le_rfl).join (rest.mono le_rfl c₂ (le_max_right ..)) (le_max_left ..)

theorem ready_append {E : Type} (leaf : Leaf → List E → List E) (dom : Leaf → List E → Prop)
    (a b : List Step) (x : List E) :
    Ready leaf dom (a++b) x ↔ Ready leaf dom a x ∧ Ready leaf dom b (runSteps leaf a x) := by
  induction a generalizing x with
  | nil => simp [Ready,runSteps]
  | cons s a ih => simp [Ready,runSteps,ih,and_assoc]

private theorem Segment.then {E : Type} {l : Leaf → List E → List E} {dom : Leaf → List E → Prop}
    {a b : List Step} {x y z : List E} (u : Segment l dom a x y) (v : Segment l dom b y z) :
    Segment l dom (a++b) x z := by
  refine ⟨(ready_append ..).mpr ⟨u.ready, ?_⟩, ?_⟩
  · rw [u.out]; exact v.ready
  · rw [run_append,u.out,v.out]

private theorem segment_one {E : Type} {l : Leaf → List E → List E} {d : Leaf → List E → Prop}
    (pre x : List E) (n : ℕ) (hn : pre.length = n) (b : Leaf) {z : List E}
    (hx : d b x) (hz : l b x = z) : Segment l d [(n,b)] (pre++x) (pre++z) := by
  subst n
  constructor
  · simp [Ready,hx]
  · change applyStep l (pre++x) (pre.length,b) = pre++z
    rw [active_step,hz]

private theorem segment_bare {E : Type} {l : Leaf → List E → List E} {d : Leaf → List E → Prop}
    (b : Leaf) (x : List E) {z : List E} (hx : d b x) (hz : l b x = z) : Segment l d [(0,b)] x z := by
  simpa only [List.nil_append] using segment_one [] x 0 rfl b hx hz

private theorem segment_repeat {E W : Type} {l : Leaf → List E → List E} {dom : Leaf → List E → Prop}
    {enc : W → List E} (move : W → W) (step : ∀ x, l .stage (enc x) = enc (move x))
    (valid : ∀ x, dom .stage (enc x)) (pre : List E) (n : ℕ) (hn : pre.length = n)
    (k : ℕ) (x : W) :
    Segment l dom (List.replicate k (n,.stage)) (pre++enc x) (pre++enc (move^[k] x)) := by
  induction k generalizing x with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ,Function.iterate_succ_apply]
    exact (segment_one pre _ n hn .stage (valid x) (step x)).then (ih (move x))

/-- The nine ordinary representation contracts imply the domain conditions
of every call, including all repeated pencil stages. -/
theorem ready_steps {E R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    {l : Leaf → List E → List E} {t : Spec R V U m} {half : R}
    {tag : X → Fin m → Bool} {fw bw : (X → R) → X → R}
    {advance : Bank R L X V → Bank R L X V}
    {wide : Bank R L X V → List E} {short : Bank R L X U → List E}
    (a : LeafSemantics l t half tag fw bw advance wide short)
    {dom : Leaf → List E → Prop} (g : LeafDomains dom wide short)
    (n : ℕ) (hw : ∀ x, (wide x).length = n) (d : ℕ) (x : Bank R L X V) :
    Ready l dom (steps n d) (wide x) := by
  let P := advance^[d]
  let y := P x
  let a₁ := gather t.extract y
  let b₁ := gather t.extract x
  let a₂ := sweep fw a₁
  let b₂ := sweep fw b₁
  let a₃ := applyTag t tag false a₂ b₂
  let b₃ := applyTag t tag true a₂ b₂
  let v := sweep bw a₃
  let w := sweep bw b₃
  let e := gather t.restore w
  let f := gather t.restore v
  let head₂ := wide y ++ wide e
  let head₃ := head₂ ++ wide (P f)
  have h₂ : head₂.length = 2*n := by simp [head₂,hw,two_mul]
  have h₃ : head₃.length = 3*n := by simp [head₃,h₂,hw]; omega
  have dup := segment_bare .duplicate _ (g.duplicate x) (a.duplicate x)
  have pre := segment_repeat advance a.stage g.stage (wide x) n (hw x) d x
  have ext := segment_bare .extract _ (g.extract x y) (a.extract x y)
  have fw₁ := segment_one (wide y) _ n (hw y) .forward (g.forward a₁ b₁) (a.forward a₁ b₁)
  have fix := segment_one (wide y) _ n (hw y) .correct (g.correct a₂ b₂) (a.correct a₂ b₂)
  have bw₁ := segment_one (wide y) _ n (hw y) .backward (g.backward a₃ b₃) (a.backward a₃ b₃)
  have rest := segment_bare .restore _ (g.restore y v w) (a.restore y v w)
  have pred := segment_repeat advance a.stage g.stage head₂ (2*n) h₂ d f
  have copy := segment_bare .copyCube _ (g.copyCube y e (P f)) (a.copyCube y e (P f))
  have cube := segment_repeat advance a.stage g.stage head₃ (3*n) h₃ (2*d) y
  have endRow := segment_bare .finish _ (g.finish y e (P f) (advance^[2*d] y))
    (a.finish y e (P f) (advance^[2*d] y))
  have cert := dup.then (pre.then (ext.then (fw₁.then (fix.then (bw₁.then (rest.then
    (pred.then (copy.then (cube.then endRow)))))))))
  simpa only [steps, List.append_assoc, List.cons_append, List.nil_append] using cert.ready

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive block matrices for the ordinary leaves of the repair script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

variable {P : Type*} [Primcodable P]

theorem pr_vcat {n : P → ℕ} {f g : P → Mat} (hn : Primrec n) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => vcat (n x) (f x) (g x) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp .snd) (hn.comp .fst)) hf
    (hg.eval .fst (Primrec.nat_sub.comp (Primrec.fst.comp .snd) (hn.comp .fst)) (Primrec.snd.comp .snd))

theorem pr_hcat {n : P → ℕ} {f g : P → Mat} (hn : Primrec n) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => hcat (n x) (f x) (g x) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp .snd) (hn.comp .fst)) hf
    (hg.eval .fst (Primrec.fst.comp .snd) (Primrec.nat_sub.comp (Primrec.snd.comp .snd) (hn.comp .fst)))

theorem pr_perLabel {r c : P → ℕ} {f : P → Mat} (hr : Primrec r) (hc : Primrec c) (hf : EntryPR f) :
    EntryPR fun x => perLabel (r x) (c x) (f x) :=
  let i := Primrec.fst.comp (Primrec.snd (α := P) (β := ℕ × ℕ))
  let j := Primrec.snd.comp (Primrec.snd (α := P) (β := ℕ × ℕ))
  Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp i (hr.comp .fst)) (Primrec.nat_div.comp j (hc.comp .fst)))
    (hf.eval .fst (Primrec.nat_mod.comp i (hr.comp .fst)) (Primrec.nat_mod.comp j (hc.comp .fst))) (.const 0)

private theorem flat_at {R : Type} {l n : ℕ} (x : Fin l → Fin n → R)
    (a : Fin l) (i : Fin n) : flat x (finProdFinEquiv (a,i)) = x a i := by
  change x ((finProdFinEquiv : Fin l × Fin n ≃ _).symm (finProdFinEquiv (a,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (a,i))).2 = _
  simp

theorem act_vcat {p a b c : ℕ} (f g : Mat) (x : Fin c → ZMod (p+1)) :
    act (a+b) c (vcat a f g) x = cat (act a c f x) (act b c g x) := by
  funext i
  refine Fin.addCases (fun u => ?_) (fun v => ?_) i
  · simp [act, vcat, cat, interpret, mulVec, dotProduct]
  · simp [act, vcat, cat, interpret, mulVec, dotProduct]

theorem act_hcat {p a b c : ℕ} (f g : Mat) (x : Fin a → ZMod (p+1)) (y : Fin b → ZMod (p+1)) :
    act c (a+b) (hcat a f g) (cat x y) = act c a f x + act c b g y := by
  funext i
  simp [act,hcat,cat,interpret,mulVec,dotProduct,Fin.sum_univ_add]

theorem act_perLabel {p l r c : ℕ} (f : Mat) (x : Fin l → Fin c → ZMod (p+1)) :
    act (l*r) (l*c) (perLabel r c f) (flat x) = flat (fun a => act r c f (x a)) := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin l × Fin r ≃ _).surjective i
  rw [flat_at]
  change (∑ j : Fin (l*c), (perLabel r c f (finProdFinEquiv (a,b)).val j.val : ZMod (p+1)) *
    flat x j) = _
  rw [← (finProdFinEquiv : Fin l × Fin c ≃ _).sum_comp]
  rw [Fintype.sum_prod_type]
  have ij {n : ℕ} (a : Fin l) (b : Fin n) :
      (finProdFinEquiv (a,b)).val / n = a.val ∧ (finProdFinEquiv (a,b)).val % n = b.val := by
    have he := (finProdFinEquiv : Fin l × Fin n ≃ _).symm_apply_apply (a,b)
    exact ⟨congrArg (fun z => z.1.val) he,congrArg (fun z => z.2.val) he⟩
  have div {n : ℕ} (a : Fin l) (b : Fin n) := (ij a b).1
  have rem {n : ℕ} (a : Fin l) (b : Fin n) := (ij a b).2
  simp only [perLabel,div,rem,flat_at,Fin.val_eq_val]
  rw [Finset.sum_eq_single a]
  · simp [act,interpret,mulVec,dotProduct]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric source matrices for the five ordinary repair leaves

One label bank has `n = labels * w` wide lanes and `c = labels * s` check
lanes. The block boundaries below match the parent script's saved banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

variable {P : Type*} [Primcodable P]

theorem pr_input (k : Kind) {n c : P → ℕ} (hn : Primrec n) (hc : Primrec c) :
    Primrec fun x => input k (n x) (c x) := by
  cases k <;> first
    | exact hn
    | exact Primrec.nat_add.comp hn hn
    | exact Primrec.nat_add.comp hn (Primrec.nat_add.comp hc hc)
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn) hn

theorem pr_output (k : Kind) {n c : P → ℕ} (hn : Primrec n) (hc : Primrec c) :
    Primrec fun x => output k (n x) (c x) := by
  cases k <;> first
    | exact hn
    | exact Primrec.nat_add.comp hn hn
    | exact Primrec.nat_add.comp hn (Primrec.nat_add.comp hc hc)
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn) hn

theorem pr_matrix (k : Kind) {p l w s m half : P → ℕ} {t : P → Tape}
    (hp : Primrec p) (hl : Primrec l) (hw : Primrec w) (hs : Primrec s) (hm : Primrec m)
    (hh : Primrec half) (ht : Primrec t) : EntryPR fun x =>
      matrix k (p x) (l x) (w x) (s x) (m x) (half x) (t x) := by
  have hn := Primrec.nat_mul.comp hl hw
  have hc := Primrec.nat_mul.comp hl hs
  have h2 := Primrec.nat_add.comp hn hn
  have h3 := Primrec.nat_add.comp h2 hn
  have z : EntryPR (fun _ : P => zeros) := .const 0
  have e := primrec_ident (X := P)
  cases k with
  | duplicate => exact pr_vcat hn e e
  | extract =>
    have H := pr_perLabel hs hw (primrec_atSlot ht (Primrec.nat_add.comp (.const 1) hm) hw)
    exact pr_vcat hn (pr_hcat hn z e) (pr_vcat hc (pr_hcat hn z H) (pr_hcat hn H z))
  | restore =>
    have G := pr_perLabel hw hs (primrec_atSlot ht (Primrec.nat_add.comp (.const 2) hm) hs)
    exact pr_vcat h2 (pr_vcat hn (pr_hcat hn e z) (pr_hcat hn z (pr_hcat hc z G)))
      (pr_hcat hn z (pr_hcat hc G z))
  | copyCube => exact pr_vcat h3 e (pr_hcat h2 (pr_hcat hn e z) z)
  | finish => exact pr_hcat h3 (pr_hcat h2 (pr_hcat hn (e.add (e.scale hh)) e) (e.neg hp)) ((e.scale hh).neg hp)

variable {p l w s m half : ℕ} (t : Tape)

theorem act_duplicate (x : Fin (l*w) → ZMod (p+1)) :
    act ((l*w)+(l*w)) (l*w) (matrix .duplicate p l w s m half t) x = cat x x := by
  simp [matrix,act_vcat]

theorem act_extract (x y : Fin l → Fin w → ZMod (p+1)) :
    act ((l*w)+((l*s)+(l*s))) ((l*w)+(l*w)) (matrix .extract p l w s m half t)
      (cat (flat x) (flat y)) =
    cat (flat y) (cat (flat fun a => (decode p w s m t).extract *ᵥ y a)
      (flat fun a => (decode p w s m t).extract *ᵥ x a)) := by
  simp only [matrix,act_vcat,act_hcat,act_zero,act_ident,zero_add,add_zero,act_perLabel]
  rfl

theorem act_restore (u : Fin l → Fin w → ZMod (p+1)) (v z : Fin l → Fin s → ZMod (p+1)) :
    act (((l*w)+(l*w))+(l*w)) ((l*w)+((l*s)+(l*s))) (matrix .restore p l w s m half t)
      (cat (flat u) (cat (flat v) (flat z))) =
    cat (cat (flat u) (flat fun a => (decode p w s m t).restore *ᵥ z a))
      (flat fun a => (decode p w s m t).restore *ᵥ v a) := by
  simp only [matrix,act_vcat,act_hcat,act_zero,act_ident,zero_add,add_zero,act_perLabel]
  rfl

theorem act_copyCube (u v z : Fin (l*w) → ZMod (p+1)) :
    act ((((l*w)+(l*w))+(l*w))+(l*w)) (((l*w)+(l*w))+(l*w)) (matrix .copyCube p l w s m half t)
      (cat (cat u v) z) = cat (cat (cat u v) z) u := by
  simp [matrix,act_vcat,act_hcat]

theorem act_finish (u v z c : Fin (l*w) → ZMod (p+1)) :
    act (l*w) ((((l*w)+(l*w))+(l*w))+(l*w)) (matrix .finish p l w s m half t)
      (cat (cat (cat u v) z) c) = u - (half : ZMod (p+1)) • (c-u) - z + v := by
  simp only [matrix,act_hcat,act_add,act_scale,act_ident,act_neg]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
  ring

end InterchangeROMRepair.Physical.LocalTable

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

theorem primrec_words {A : Type*} [Primcodable A] : Primrec₂ (@words A) := by
  let step (a : List A) (v : ℕ × List (List A)) :=
    a.flatMap fun k => v.2.map (k :: ·)
  have hs : Primrec₂ step := by
    change Primrec fun v : List A × (ℕ × List (List A)) => step v.1 v.2
    apply Primrec.list_flatMap Primrec.fst
    change Primrec fun v : (List A × (ℕ × List (List A))) × A => v.1.2.2.map (v.2 :: ·)
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.nat_rec (Primrec.const ([[]] : List (List A))) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun v => step a (n,v)) ih

theorem primrec_dot {c w : X → List ℕ} {n : X → ℕ}
    (hc : Primrec c) (hw : Primrec w) (hn : Primrec n) :
    Primrec fun x => dot (c x) (w x) (n x) := by
  let step (x : X) (v : ℕ × ℕ) := v.2 + (c x).getD v.1 0 * (w x).getD v.1 0
  have hs : Primrec₂ step := by
    change Primrec fun v : X × (ℕ × ℕ) => step v.1 v.2
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) <| Primrec.nat_mul.comp
      ((Primrec.list_getD 0).comp (hc.comp .fst) (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (hw.comp .fst) (Primrec.fst.comp Primrec.snd))
  have he (x : X) (i : ℕ) : i.rec 0 (fun i s => step x (i,s)) = dot (c x) (w x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun s => step x (i,s)) ih
  exact ((Primrec.nat_rec (Primrec.const 0) hs).comp Primrec.id hn).of_eq fun x => he x (n x)

theorem primrec_matrixRows {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => matrixRows (p x) (n x) (matrix x)) := by
  apply Primrec.list_map (primrec_words.comp (Primrec.list_range.comp hp) hn)
  change Primrec fun v : X × List ℕ => (v.2,(matrix v.1).map fun c => dot c v.2 (n v.1) % p v.1)
  apply Primrec.snd.pair
  apply Primrec.list_map (hm.comp Primrec.fst)
  change Primrec fun v : (X × List ℕ) × List ℕ => dot v.2 v.1.2 (n v.1.1) % p v.1.1
  exact Primrec.nat_mod.comp (primrec_dot Primrec.snd (Primrec.snd.comp Primrec.fst)
    (hn.comp (Primrec.fst.comp Primrec.fst))) (hp.comp (Primrec.fst.comp Primrec.fst))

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective spellings of literal bank tables

Control generation uses the P192 four-letter alphabet. These formulas give the
actual spelling of each generated tree, including the terminator of every nested
forest. The emitted ROM can therefore consume numerical lists directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

private theorem spelling_numeral_succ (n : ℕ) :
    spelling (numeral (n+1)) = 2 :: 0 :: spelling (numeral n) := by
  rw [numeral,tally_succ,send_cons,spelling_fork]
  rfl

theorem primrec_spelling_numeral : Primrec (fun a => spelling (numeral a)) := by
  let step (_ : Unit) (v : ℕ × List ℕ) := 2 :: 0 :: v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_cons.comp
      (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).to₂
  have he (i : ℕ) : i.rec [0] (fun i s => step () (i,s)) = spelling (numeral i) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg (fun s => 2::0::s) ih).trans (spelling_numeral_succ i).symm
  exact ((Primrec.nat_rec (Primrec.const [0]) hs).comp (Primrec.const ()) Primrec.id).of_eq he

theorem primrec_spelling_numeralWord : Primrec (fun w => spelling (numeralWord w)) := by
  let step (_ : List ℕ) (v : ℕ × List ℕ) := 2 :: spelling (numeral v.1) ++ v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_append.comp
      (primrec_spelling_numeral.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const [0]) hs).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [id_eq,List.foldr_cons,step,numeralWord,Task.forest_cons,spelling_fork] using
      congrArg (fun s => 2 :: spelling (numeral a) ++ s) ih

variable {X : Type*} [Primcodable X]

theorem primrec_spelled_matrixTable {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => spelledTable (matrixTable (p x) (n x) (matrix x))) := by
  simp only [spelledTable,matrixTable,List.map_map,Function.comp_def]
  apply Primrec.list_map (primrec_matrixRows hp hn hm)
  exact ((primrec_spelling_numeralWord.comp (Primrec.fst.comp Primrec.snd)).pair
    (primrec_spelling_numeralWord.comp (Primrec.snd.comp Primrec.snd))).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableDecode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a repair ROM slot to a physical matrix table

Each repair slot is a flat row-major blob. Both physical orders are explicit
lists of row numbers. Compiling the table is primitive recursive jointly in
the modulus, slot number, row pitch, both orders and every word on the ROM.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.InterchangeROMRepair

variable {X : Type} [Primcodable X]

theorem primrec_gatherRows {p : X → ℕ} {outIdx inIdx : X → List ℕ} {f : X → Raw.Mat}
    (hp : Primrec p) (ho : Primrec outIdx) (hi : Primrec inIdx) (hf : Raw.EntryPR f) :
    Primrec fun x => gatherRows (p x) (outIdx x) (inIdx x) (f x) := by
  apply Primrec.list_map ho
  change Primrec fun v : X × ℕ => (inIdx v.1).map fun j => f v.1 v.2 j % (p v.1+1)
  apply Primrec.list_map (hi.comp Primrec.fst)
  exact (Primrec.nat_mod.comp (hf.eval (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.succ.comp (hp.comp (Primrec.fst.comp Primrec.fst)))).to₂

end InterchangeROMTable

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

theorem primrec_alignedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => alignedFactor (f x) (o x) (C x)) := by
  have plus {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => g x + c) :=
    Primrec.nat_add.comp hg (Primrec.const c)
  have times {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => c * g x) :=
    Primrec.nat_mul.comp (Primrec.const c) hg
  have hv : Primrec (fun x => volumeFactor (f x) (o x) (C x)) :=
    plus (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hf (plus hc 3))
      (Primrec.nat_mul.comp ho (plus hc 2))) hc) 12
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 3000) (times (plus hf 1) 401)) (times (plus ho 1) 250))
    (times ho 2)) (plus hv 1)

theorem primrec_packedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => packedFactor (f x) (o x) (C x)) :=
  primrec_alignedFactor hf ho (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_alignedFactor hf ho hc) hc)
    (Primrec.const 2))

theorem primrec_wordClock : Primrec wordClock := by
  unfold wordClock
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 50) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.const 1)))
    (Primrec.snd.comp Primrec.snd)).to₂

theorem wordClock_spelledTable (tab : List (Tree × Tree)) :
    wordClock (spelledTable tab) = RegisterTable.cost tab := by
  induction tab with
  | nil => rfl
  | cons uv tab ih =>
    simp only [wordClock, spelledTable, List.map_cons, List.foldr_cons, spelling,
      List.length_map, Tree.spell_length, RegisterTable.cost] at *
    rw [ih]

theorem primrec_romPayloadFactor {X : Type} [Primcodable X] {n m : X → ℕ} {bytes : X → SpellingTable}
    (hn : Primrec n) (hm : Primrec m) (hb : Primrec bytes) :
    Primrec (fun x => romPayloadFactor (n x) (m x) (bytes x)) :=
  primrec_packedFactor hn hm (Primrec.nat_mul.comp (Primrec.const 2) (primrec_wordClock.comp hb))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four-register modular matrix instructions on packed interchange streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space InterchangeROMTable

private theorem numeral_stripe {p n : ℕ} (x : Fin n → ZMod p) :
    stripe (Series.natural n) (fun k => numeral (x k).val) = numeralWord (residues x) := by
  simp only [numeralWord, residues, stripe_simple, Series.natural, Series.fixed]
  have eq : List.ofFn (fun i => (x i).val) = (List.finRange n).map (fun i => (x i).val) := by
    apply List.ext_getElem <;> simp
  rw [eq, Task.forest_map]

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomROM
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem romPayload_bounded {n m : ℕ} {A : Type} {P : A → Type} (k : Fin n)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : (a : A) → P a → Fin n → Tree) (w : (a : A) → P a → Fin m → Tree) (tab : List (Tree × Tree))
    (ht : ∀ a j, RegisterLookup.read tab (stripe (Series.natural n) (v a j)) = stripe (Series.natural m) (w a j) ∧
      (stripe (Series.natural n) (v a j), stripe (Series.natural m) (w a j)) ∈ tab)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bytes := spelledTable tab
    let D := romPayloadFactor n m bytes * (rows.count * (width + 1) + 1)
    BoundedFits env (romPayload k.val m bytes)
      (pile 0 (stripe (Series.natural n) (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe (Series.natural m) (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  have h := romLayout_bounded (Series.natural n) (Series.natural m) k rows payload width hw v w tab ht env r base hr
  have idx : (Series.natural n).explore.idxOf k = k.val := List.idxOf_finRange k
  simpa only [Series.count_natural, idx] using h

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (numeral_stripe)

/-- The effective numeric matrix file acts at every actual residue vector in the bank. -/
theorem romMatrix_bounded {p n m : ℕ} [NeZero p] (k : Fin n) (M : Matrix (Fin m) (Fin n) (ZMod p))
    {A : Type} {P : A → Type} (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ)
    (hw : ∀ a, (payload a).count ≤ width) (x : (a : A) → P a → Fin n → ZMod p)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bytes := spelledTable (matrixTable p n (List.ofFn fun i => residues (M i)))
    let D := romPayloadFactor n m bytes * (rows.count * (width + 1) + 1)
    BoundedFits env (romPayload k.val m bytes)
      (pile 0 (stripe (Series.natural n) fun z => stripe rows fun a =>
        stripe (payload a) fun j => numeral (x a j z).val) r)
      (pile 0 (stripe (Series.natural m) fun z => stripe rows fun a =>
        stripe (payload a) fun j => numeral (M.mulVec (x a j) z).val) r) D (base + D) D := by
  apply romPayload_bounded k rows payload width hw _ _ _ _ env r base hr
  intro a j
  simpa only [numeral_stripe] using matrixTable_correct M (x a j)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed execution of the five local Hermite matrices

Each input lane carries a full address stream. Every address may have a
different number of payload positions. The numeric matrix is applied to the
residue vector at every such position in one P192 program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax Raw

private theorem range_ofFn (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi h'
    simp

private theorem coefficient_rows (p n c : ℕ) (f : Raw.Mat) :
    coefficients p n c f = List.ofFn (fun i => residues (Raw.interpret p n c f i)) := by
  unfold coefficients gatherRows
  apply List.ext_getElem
  · simp
  · intro i hi h'
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simpa only [Raw.interpret,residues,ZMod.val_natCast] using range_ofFn c (fun j => f i j % (p+1))

theorem render_length {A : Type} {P : A → Type} {p n : ℕ} (rows : Series A) (pay : (a : A) → Series (P a))
    (x : Vector P p n) : (render rows pay x).length = n := List.length_ofFn

private theorem stripe_render {A : Type} {P : A → Type} {p n : ℕ} (rows : Series A)
    (pay : (a : A) → Series (P a)) (x : Vector P p n) :
    Task.forest id (render rows pay x) =
      stripe (Series.natural n) (fun i => stripe rows fun a => stripe (pay a) fun j => numeral (x a j i).val) := by
  simp only [render,List.ofFn_eq_map,stripe,Series.tab,Series.natural,Series.fixed]

theorem matrixCommand_bounded {p r c : ℕ} (hc : 0 < c) (f : Raw.Mat) (H : Tree)
    {A : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a)) (width : ℕ)
    (hw : ∀ a, (pay a).count ≤ width) (x : Vector P p c) (env : Env) (deck : Deck) (base : ℕ)
    (hd : DeckCap base deck) :
    let v := render rows pay x
    let a := charge p r c f H rows.count width v
    BoundedFits env (matrixCommand p r c f) (pile 0 (packet H v) deck)
      (pile 0 (packet H (render rows pay (applyMatrix r f x))) deck) a.time (base+a.cap) a.depth := by
  let D := romPayloadFactor c r (bytes p r c f) * (rows.count*(width+1)+1)
  let d := pile 1 H deck
  have leaf :
      Fits env (romPayload 0 r (bytes p r c f)) (pile 0 (Task.forest id (render rows pay x)) d)
        (pile 0 (Task.forest id (render rows pay (applyMatrix r f x))) d) D := by
    have h := (romMatrix_bounded (⟨0,hc⟩ : Fin c) (Raw.interpret p r c f) rows pay width hw x env d _ (hd.pile 1 H)).fits
    simpa only [D,bytes,coefficient_rows,stripe_render,applyMatrix,act] using h
  let u := Task.forest id (render rows pay x)
  let v := Task.forest id (render rows pay (applyMatrix r f x))
  have mv := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) H env (pile 0 u deck)
  have back := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) H env (pile 0 v deck)
  rw [pile_comm 1 _ deck 0 _ (by decide)] at mv back
  have full : Fits env (matrixCommand p r c f) (pile 0 (.fork H u) deck) (pile 0 (.fork H v) deck)
      (84*H.count+D+11) := (fits_pair (mv.join (leaf.join
        (back.join (fits_pack _ _ _ _ _))))).mono (by omega)
  exact BoundedFits.of_fits full (fun i => by
    have := hd.pile 0 (packet H (render rows pay x)) i
    change (letters (pile 0 (packet H (render rows pay x)) deck) i).length + (84*H.count+D+11) ≤
      base+((packet H (render rows pay x)).count + (84*H.count+D+11))
    omega) le_rfl

theorem primrec_factor {X : Type} [Primcodable X] (k : Kind)
    {p l w s m half : X → ℕ} {t : X → Tape} (hp : Primrec p) (hl : Primrec l)
    (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (hh : Primrec half) (ht : Primrec t) :
    Primrec fun x => factor k (p x) (l x) (w x) (s x) (m x) (half x) (t x) := by
  have ni := pr_input k (Primrec.nat_mul.comp hl hw) (Primrec.nat_mul.comp hl hs)
  have no := pr_output k (Primrec.nat_mul.comp hl hw) (Primrec.nat_mul.comp hl hs)
  exact primrec_romPayloadFactor ni no (primrec_spelled_matrixTable (Primrec.succ.comp hp) ni
    (primrec_gatherRows hp (Primrec.list_range.comp no) (Primrec.list_range.comp ni) (pr_matrix k hp hl hw hs hm hh ht)))

open _root_.OAI.Computability.NearSquareRoot (stripe_symbols_injective)

variable {A : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a))

theorem render_injective {p n : ℕ} : Function.Injective (render (p:=p) (n:=n) rows pay) := by
  intro x y h
  have hi := List.ofFn_inj.mp h
  funext a j i
  have hrow := congrFun hi i
  have H : (fun a => stripe (pay a) (fun j => numeral (x a j i).val)) =
      (fun a => stripe (pay a) (fun j => numeral (y a j i).val)) :=
    stripe_symbols_injective rows (symbol:=id) Function.injective_id hrow
  have Hj : (fun j => (x a j i).val) = (fun j => (y a j i).val) :=
    stripe_symbols_injective (pay a) numeral_injective (congrFun H a)
  exact ZMod.val_injective _ (congrFun Hj j)

theorem eval_render (k : Kind) (p l w s m half : ℕ) (t : Tape) (x : Vector P p (inputs k l w s)) :
    eval rows pay k p l w s m half t (render rows pay x) =
      render rows pay (applyMatrix (outputs k l w s) (matrix k p l w s m half t) x) := by
  unfold eval
  rw [Function.leftInverse_invFun (render_injective ..)]

theorem bounded (k : Kind) {p l w s m half : ℕ} (t : Tape) (hn : 0 < l*w) (H : Tree)
    (width : ℕ) (hw : ∀ a, (pay a).count ≤ width) (xs : List Tree)
    (hx : domain rows pay p (inputs k l w s) xs) (env : Env) (r : Deck) (base : ℕ) (hd : DeckCap base r) :
    let z := charge p (outputs k l w s) (inputs k l w s) (matrix k p l w s m half t) H rows.count width xs
    BoundedFits env (command k p l w s m half t) (pile 0 (packet H xs) r)
      (pile 0 (packet H (eval rows pay k p l w s m half t xs)) r) z.time (base+z.cap) z.depth := by
  obtain ⟨x, rfl⟩ := hx
  rw [eval_render]
  apply matrixCommand_bounded _ _ H rows pay width hw x env r base hd
  cases k <;> simp only [inputs,input] <;> omega

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary bank semantics for the local commands

Each output slot has its physical label followed by its component lane. Both
orders are the ones used by the ground matrix and the cubic script.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication.Code IntegerMultiplication.Strip Raw
variable {A X : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a))
    (key : (a : A) → P a → X) {p l w s m half n : ℕ} (t : Tape)

@[simp] theorem bank_length (x : Bank (ZMod (p+1)) (Fin l) X (Fin n)) :
    (bank rows pay key x).length = l*n := render_length ..

private theorem transfer (k : Kind) (p l w s m half : ℕ) (t : Tape)
    (x : Vector P p (inputs k l w s)) (y : Vector P p (outputs k l w s))
    (h : ∀ a j, act _ _ (matrix k p l w s m half t) (x a j) = y a j) :
    eval rows pay k p l w s m half t (render rows pay x) = render rows pay y := by
  rw [eval_render]
  exact congrArg (render rows pay) (funext (fun a => funext (h a)))

theorem duplicate (x : Bank (ZMod (p+1)) (Fin l) X (Fin w)) :
    eval rows pay .duplicate p l w s m half t (bank rows pay key x) =
      bank rows pay key x ++ bank rows pay key x := by
  simp only [bank, ← render_cat]
  apply transfer
  intro a j
  exact act_duplicate t _

variable [Fact (p+1).Prime]

theorem extract (x y : Bank (ZMod (p+1)) (Fin l) X (Fin w)) :
    eval rows pay .extract p l w s m half t (bank rows pay key x ++ bank rows pay key y) =
      bank rows pay key y ++
        (bank rows pay key (gather (decode p w s m t).extract y) ++
         bank rows pay key (gather (decode p w s m t).extract x)) := by
  simp only [bank, ← render_cat]
  apply transfer
  intro a j
  exact act_extract t _ _

theorem restore (u : Bank (ZMod (p+1)) (Fin l) X (Fin w)) (v z : Bank (ZMod (p+1)) (Fin l) X (Fin s)) :
    eval rows pay .restore p l w s m half t
      (bank rows pay key u ++ (bank rows pay key v ++ bank rows pay key z)) =
      (bank rows pay key u ++ bank rows pay key (gather (decode p w s m t).restore z)) ++
        bank rows pay key (gather (decode p w s m t).restore v) := by
  simp only [bank, ← render_cat]
  apply transfer
  intro a j
  exact act_restore t _ _ _

omit [Fact (p+1).Prime] in
theorem copyCube (u v z : Bank (ZMod (p+1)) (Fin l) X (Fin w)) :
    eval rows pay .copyCube p l w s m half t
      ((bank rows pay key u ++ bank rows pay key v) ++ bank rows pay key z) =
      ((bank rows pay key u ++ bank rows pay key v) ++ bank rows pay key z) ++ bank rows pay key u := by
  simp only [bank, ← render_cat]
  apply transfer
  intro a j
  exact act_copyCube t _ _ _

theorem finish (u v z c : Bank (ZMod (p+1)) (Fin l) X (Fin w)) :
    eval rows pay .finish p l w s m half t
      (((bank rows pay key u ++ bank rows pay key v) ++ bank rows pay key z) ++ bank rows pay key c) =
      bank rows pay key (u - (half : ZMod (p+1)) • (c-u) - z + v) := by
  simp only [bank, ← render_cat]
  apply transfer
  intro a j
  exact act_finish t _ _ _ _

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected repair instruction stream on native packed payloads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical

open Interchange StageScript Matrix SwapSpectrum
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeSlots InterchangeSpectralFibre Support RectangleAtlas CommonRegisters Space InterchangeROM

variable {R L V U D B H : Type} [Field R] [Fintype U] [Fintype V]
  [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] {r : B → Rectangle L}
  {a b m : ℕ} [NeZero b] {A : RectangleAtlas r a} {P G S : Tape} {f : ℕ}

/-- A whole packed row moves in one recursive transfer, with its payload index preserved. -/
theorem schedule_payload_of_pull [DecidableEq V] [DecidableEq R] (I J : H → L)
    (g : StageRoute.Layout r (Fin m) (Positions P G S a m b f))
    (pull : ∀ (j : Fin m) (v : L) z, (g.S j v).symm (g.T j v z) = InterchangeSpectralRequest.swapAt (mainRank a j) z)
    (M : Matrix H H R) (hM : (rectangleMatrix (K := R) r).submatrix id J * M *
      (rectangleMatrix r).submatrix I id = rectangleMatrix r)
    (t : Spec R V U m) (d : ℕ) (half : R) (hh : 2*half=1) (ht : accepts t d half = true)
    (x : Bank R L (Positions P G S a m b f × D) V) :
    schedule t half (flags ∘ Prod.fst) (lift (directions false half)) (lift (directions true half))
      ((eval (withPayload D g).perm (stageBank r I J t M))^[d]) x = swapPayload x := by
  funext w z i
  let s := RepairSchedule.mainSlots a m
  let k := key s (numerical z.1) z.1.1 z.1.2.2.1 z.1.2.2.2.2
  let u := numerical z.1 ∘ s
  have hs : k u = z.1 := key_self s z.1
  have hp (j : Fin m) (v : L) (y : Address (Fin m) (Fin (b^f))) :
      (g.S j v).symm (g.T j v (k y)) = k (swap j y) :=
    (pull j v (k y)).trans (key_swap s _ _ _ _ y j).symm
  let kp := withPayloadKey k z.2
  have ht' (y : Address (Fin m) (Fin (b^f))) : flags (kp y).1 = addressSign y := by
    funext j
    simp [kp,withPayloadKey,flags,s,k,key,numerical,InterchangeSpectralRequest.key,addressSign]
  have hf := lift_key (directions false half) _ k
    (forward_key s _ _ _ _ half hh (List.finRange m)) z.2
  have hb := lift_key (directions true half) _ k
    (inverse_key s _ _ _ _ half hh (List.finRange m)) z.2
  have h := schedule_on_fibre t d half hh (flags ∘ Prod.fst) _ _ _ kp w
    (fun y => stageBank_iterate r I J t M hM (withPayload D g) kp (withPayload_pull g k z.2 swap hp) y w d)
    hf hb ht' x
  have hout := congrFun (congrFun h i) u
  rw [run_correct _ _ _ hh ht] at hout
  change schedule t half _ _ _ _ x w (k u,z.2) i = x w (k (SwapRepair.swapAll u),z.2) i at hout
  have hz := key_swapAll s (numerical z.1) z.1.1 z.1.2.2.1 z.1.2.2.2.2 u
  change k (SwapRepair.swapAll u) = swapMain s (k u) at hz
  simpa only [hz,hs,swapPayload,Prod.mk.eta,s] using hout

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry of the physical small-row bank and the full reserve ledger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeFrame NearSquareRoot.InterchangeROMExpose

theorem grouped_counts (i : Input) (W : ℕ) (hW : 3≤W) (hw : W ≤ i.b) :
    3*(groupedRows i W).count ≤ 2*i.req.rows.count ∧
    i.b*(groupedRows i W).count = BatchRows.groups i.b W*i.req.rows.count := by
  have same : (rowsAt i i.b).count=i.req.rows.count := (row_counts i).2.2
  rw [← same]
  exact ⟨(Nat.mul_le_mul_right _ hW).trans
    (BatchFrame.row_volume (ord i) (axisP i) (axisG i) (axisB i) (axisF i) (by omega) hw ()),
    BatchFrame.row_volume_exact (ord i) (axisP i) (axisG i) (axisB i) (axisF i) W ()⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursionOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unscaled stage clocks for a fixed recursive parent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeSpace NearSquareRoot.Space NearSquareRoot.InterchangeROMFrame

variable {X : Type} {job : Job X} {parent cmd : Cmd} {sm fu : List X}
    {input output : Tree} {work park returns : ℕ}

theorem At.mono (h : At parent cmd job sm fu input output work park returns) {w reserve d : ℕ}
    (hw : work ≤ w) (hp : park ≤ reserve) (hd : returns ≤ d) :
    At parent cmd job sm fu input output w reserve d := by
  intro env t a r call deck base live
  exact (h env t a r call deck base live).mono (Nat.add_le_add_right hw _)
    (Nat.add_le_add_left (max_le_max (Nat.add_le_add_right hw _) (Nat.add_le_add_right hp _)) _)
    (max_le_max (Nat.add_le_add_right hw _) (Nat.add_le_add_right hd _))

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of native stages under one literal recursive binder -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROM

variable {X : Type} {job : Job X} {parent c d : Cmd} {s f s' f' : List X}
    {u v z : Tree} {w w' p p' r r' : ℕ}

/-- A local frame-generating step returns before any child. -/
theorem At.local_run (h : ∀ env deck base, DeckCap base deck →
      BoundedFits (parent::env) c (pile 0 u deck) (pile 0 v deck) w (base+w) w) :
    At parent c job [] [] u v w 0 0 := by
  intro env t a k _ deck base live
  simpa only [List.nil_append,List.map_nil,List.sum_nil,childPeak,List.foldr_nil,
    Nat.add_zero,Nat.zero_add,Nat.max_zero] using h env deck base live

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native command for banking, the cubic main swap, and the outer reserve swaps
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port IntegerMultiplication.Loom
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeSpectralFibre

theorem record_size {p : ℕ} [NeZero p] {t : Tree} {w : ℕ} (h : record (@value p) w t) :
    t.count ≤ (2*p+3)*(w+1) := by
  obtain ⟨v,rfl⟩ := h
  have sz : ∀ j, ((@value p ∘ v) j).count ≤ 2*p+1 := by
    intro j
    change size (tally (v j).val) ≤ _
    rw [size_tally,tally_length]
    have := (v j).val_lt
    omega
  have bound := stripe_size (Series.natural w) _ _ sz
  rw [Series.count_natural] at bound
  exact bound.trans ((Nat.add_le_add (Nat.mul_le_mul_left w (show 2*p+1+1≤2*p+3 by omega))
    (show 1≤2*p+3 by omega)).trans_eq (by ring))

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankMain
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instDecidablePredCoefficientsGood _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unbanking the selected main-field swap on native center values -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMExpose
  NearSquareRoot.InterchangeSpectralFibre

/-- Each genuine digit recovers its row in the bank. Swapping the main fields
inside that row preserves both of its prefix coordinates. -/
theorem gather_main {b a m W : ℕ} (q : Request b) (hb : 2 ≤ b)
    (hn : 0 < a+m+a) (hw : a+m+a < q.width) (ok : q.Admissible) (hW : 0 < W) :
    let i := InterchangeROMStars.frame a m q hb hn hw ok
    BatchFrame.gather (axisP i) (axisG i) (axisB i) (axisF i) hW
      (fun u _ => paddedRow i u ∘ swapMain (OuterReserves.main a m)) () =
      centerValues i ∘ swapMain (OuterReserves.main a m) := by
  intro i
  funext k
  simp only [BatchFrame.gather,paddedRow,BatchFrame.padded,Function.comp_apply,swapMain,
    Equiv.symm_apply_apply,BatchRows.select_row_group]
  change centerValues i _ = centerValues i (swapMain _ k)
  apply congrArg (centerValues i)
  apply Prod.ext
  · exact (BatchFrame.prefixView (axisP i ()) i.b).cast.apply_symm_apply k.1
  · rfl

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Opening a bank of flat center rows

Each numeric selector preserves the three shared rulers during its scan, then
carves the selected row. The first carved row supplies the prefix scaffold used
to discard padding during the inverse bank permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication Code Strip
open CommonRegisters GeneratorSyntax LoomRegisters Space InterchangeROMBankCarve

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)

private theorem cell_count {A : Type} (s : Series A) (f : A → Tree) (a : A) :
    (f a).count ≤ (stripe s f).count := by
  rw [stripe_simple]
  exact count_le_forest f (s.complete a)

private theorem selectRun {W : ℕ} (header : Tree) (v : Fin W → Tree) (i : Fin W) :
    Run (InterchangeROM.underHeader (cellCommand i.val)) 105 106
      (.fork header (stripe (Series.natural W) v)) (.fork header (v i)) := by
  let b := stripe (Series.natural W) v
  intro env r base hb
  have read (d : Deck) : Fits env (cellCommand i.val) (pile 0 b d) (pile 0 (v i) d) (90*b.count) := by
    have e := cell_fits v (List.finRange W) _ i (List.getElem?_idxOf (List.mem_finRange i)) env d
    rw [List.idxOf_finRange] at e
    change Fits _ _ (pile 0 (stripe (Series.natural W) v) _) _ (90 * (stripe (Series.natural W) v).count)
    simpa only [stripe_simple,Series.natural,Series.fixed] using e
  have run := InterchangeROM.underHeader_fits header b (v i) _ _ env read r
  let V := amount (.fork header b) (.fork header (v i))
  change BoundedFits env _ (pile 0 (.fork header b) r) _ (105*V) (base+106*V) (106*V)
  have time : 84*header.count+90*b.count+11 ≤ 105*V := by dsimp [V,amount,Tree.count]; omega
  exact BoundedFits.of_fits (run.mono time)
    (fun j => by have := hb.pile 0 (.fork header b) j; dsimp only [V,amount,Tree.count] at *; omega)
    (by omega)

private theorem scaffoldRun {W : ℕ} (hw : 0 < W) {A : Type} (p : Series A)
    (v : Fin W → A → Tree) :
    let b := stripe (Series.natural W) (fun u => stripe p (v u))
    Run (scaffold 0) 441 442 b (b.fork (stripe p (fun _ => .atom false))) := by
  intro b env r base hb
  let i : Fin W := ⟨0,hw⟩
  have h := scaffold_fits (Series.natural W) p (fun x u => v u x) i env r
  change Fits _ (scaffold ((List.finRange W).idxOf i)) _ _ _ at h
  rw [List.idxOf_finRange] at h
  change Fits env (scaffold 0) _ _ (430*b.count+10) at h
  let V := amount b (b.fork (stripe p (fun _ => .atom false)))
  have time : 430*b.count+10 ≤ 441*V := by dsimp [V,amount,Tree.count]; omega
  exact BoundedFits.of_fits (h.mono time)
    (fun j => by have := hb.pile 0 b j; dsimp only [V,amount,Tree.count] at *; omega)
    (by change 441*V ≤ 442*V; omega)

/-- Named physical run, including preservation of the shared row rulers while
selecting each column and construction of the blank prefix scaffold. Only
the time coefficient depends on the width of the bank. -/
theorem open_run {W : ℕ} (hw : 0 < W) {A D T : Type} (p : Series A) (d : Series D) (t : Series T)
    (hp : 0 < p.count) (hd : 0 < d.count) (ht : 0 < t.count) (v : Fin W → (A × D) × T → Tree) :
      let rows := Series.natural W
      let input := Tree.fork (send (tally p.count,tally d.count,tally t.count))
        (stripe rows (fun i => stripe ((p.cart d).cart t) (v i)))
      let bank := stripe rows (fun i => stripe p (fun a => stripe d (fun j => stripe t (fun k => v i ((a,j),k)))))
      Run (openBank W) (openTime W) openSpace input (.fork bank (stripe p (fun _ => .atom false))) := by
  intro rows input bank
  let head := send (tally p.count,tally d.count,tally t.count)
  let flat (i : Fin W) := stripe ((p.cart d).cart t) (v i)
  let record (i : Fin W) (a : A) := stripe d (fun j => stripe t fun k => v i ((a,j),k))
  let nested (i : Fin W) := stripe p (record i)
  have lane (i : Fin W) : Run (openCell i.val) (chainCoeff 105 carveCoeff 1) (chainCoeff 106 carveCoeff 1) input (nested i) := by
    apply (selectRun head flat i).join (carve_run p d t hp hd ht (v i))
    have sub := cell_count rows flat i
    change (Tree.fork head (flat i)).count ≤ 1*amount (.fork head (stripe rows flat)) (nested i)
    simp only [one_mul,amount,Tree.count]
    omega
  apply (numeric_series openCell input nested lane).join (scaffoldRun hw p record)
  change bank.count ≤ 1 * amount input (.fork bank _)
  simp only [one_mul,amount,Tree.count]
  omega

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankPack
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Banking the raw center stream in physical register order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

theorem groups_pos {b W : ℕ} (hb : 0 < b) (hW : 0 < W) : 0 < BatchRows.groups b W := by
  have h := BatchRows.le_groups_volume (b := b) hW
  by_contra! hn
  rw [Nat.le_zero.mp hn,Nat.mul_zero] at h
  omega

theorem bankRaw_run {P T : Type} (p : Series P) (t : Series T) {b W : ℕ}
    (hp : 0 < p.count) (ht : 0 < t.count) (hb : 0 < b) (hW : 0 < W)
    (v : (P × Fin b) × T → Tree) :
    Run (bank b W) (bankTime b W) bankSpace
      ((ruler p (Series.natural b) t).fork (flat p (Series.natural b) t v))
      (stripe (Series.natural W) (fun u => flat p (Series.natural (BatchRows.groups b W)) t
        (fun z => v ((z.1.1,BatchRows.select hb u z.1.2),z.2)))) := by
  let d := Series.natural b
  let g := Series.natural (BatchRows.groups b W)
  let w := Series.natural W
  let y (u : Fin W) (z : (P × Fin (BatchRows.groups b W)) × T) := v ((z.1.1,BatchRows.select hb u z.1.2),z.2)
  let src := (ruler p d t).fork (flat p d t v)
  let dst := stripe w (fun u => flat p g t (y u))
  let pending := stripe w (fun u => nested p g t (y u))
  have hd : 0 < d.count := by simpa [d] using hb
  have hg : 0 < g.count := by simpa [g] using groups_pos hb hW
  have first := carve_run p d t hp hd ht v
  have second := pad_run (W := W) p hb (fun x j => stripe t (fun z => v ((x,j),z)))
  have m₁ : (nested p d t v).count ≤ 5*amount src pending := by
    have h := nested_le_flat p d t hd ht v
    change (nested p d t v).count ≤ 5*(flat p d t v).count at h
    dsimp only [src,amount,Tree.count]
    omega
  have left := first.join second m₁
  have right := map_run w (fun u => nested p g t (y u)) (fun u => flat p g t (y u))
    (fun u => flatten_run p g t hp hg ht (y u))
  have m₂ : pending.count ≤ 5*amount src dst := by
    have h := stripe_counts_le w (fun u => nested p g t (y u)) (fun u => flat p g t (y u))
      (by decide : 0 < 5) (fun u => nested_le_flat p g t hg ht (y u))
    change pending.count ≤ 5*dst.count at h
    dsimp only [amount]
    omega
  exact left.join right m₂

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankUnpad
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the genuine digits from a padded bank

The supplied blank row scaffold transposes the bank to prefix-major order.
At each prefix the quotient and remainder select one cell for each genuine
digit, omitting all padding in the final group. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space NearSquareRoot.GeneratorSyntax

private theorem join_small {p q : Cmd} {t k u l : ℕ} {x y z : Tree}
    (hp : Run p t k x y) (hq : Run q u l y z) (hy : y.count ≤ x.count) :
    Run (p.join q) (2*t+u+2) (2*k+l+1) x z := by
  intro env r base hr
  let V := amount x z
  have vpos : 1 ≤ V := by dsimp [V,amount]; omega
  have A : amount x y ≤ 2 * V := by dsimp [V,amount]; omega
  have B : amount y z ≤ V := by dsimp [V,amount]; omega
  have first := hp env r base hr
  have second := hq env r base hr
  have ts := Nat.mul_le_mul_left t A
  have ks := Nat.mul_le_mul_left k A
  have us := Nat.mul_le_mul_left u B
  have ls := Nat.mul_le_mul_left l B
  have dt : k * amount x y ≤ 2*k*V := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using ks
  have tt : t * amount x y ≤ 2*t*V := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using ts
  let cap := base + (2*k+l+1)*V
  let depth := (2*k+l+1)*V
  have h₁ := first.mono le_rfl
    (show _ ≤ cap by dsimp only [cap]; simp only [Nat.add_mul,Nat.one_mul]; omega) dt
  have h₂ := second.mono le_rfl
    (show _ ≤ cap by dsimp only [cap]; simp only [Nat.add_mul,Nat.one_mul]; omega)
    (show _ ≤ depth by dsimp only [depth]; simp only [Nat.add_mul,Nat.one_mul]; omega)
  apply (h₁.join h₂ (by dsimp only [depth]; simp only [Nat.add_mul,Nat.one_mul]; omega)).mono _
    le_rfl le_rfl
  change _ ≤ (2*t+u+2)*V
  simp only [Nat.add_mul]
  omega

private theorem entry_le {A : Type} (s : Series A) (v : A → Tree) (i : A) :
    (v i).count ≤ (stripe s v).count := by
  rw [stripe_simple]
  exact count_le_forest v (s.complete i)

theorem unpadCell_run {b W : ℕ} (hW : 0 < W) (d : Fin b)
    (v : Fin W → Fin (BatchRows.groups b W) → Tree) :
    Run (unpadCell W d.val) 272 274
      (stripe (Series.natural W) (fun u => stripe (Series.natural (BatchRows.groups b W)) (v u)))
      (v (BatchRows.row hW d) (BatchRows.group hW d)) :=
  join_small (numeric_cell (BatchRows.row hW d) (fun u => stripe (Series.natural _) (v u)))
    (numeric_cell (BatchRows.group hW d) (v (BatchRows.row hW d)))
    (entry_le (Series.natural W) (fun u => stripe (Series.natural _) (v u)) (BatchRows.row hW d))

private theorem blanks_count {A : Type} (p : Series A) :
    (stripe p (fun _ => Tree.atom false)).count = 2 * p.count + 1 := by
  rw [stripe_simple]
  change (Task.forest _ p.explore).count = 2 * p.explore.length + 1
  induction p.explore with
  | nil => rfl
  | cons a l ih =>
    simp only [Task.forest_cons, Tree.count, List.length_cons, Nat.mul_add, Nat.mul_one] at *
    omega

/-- Both dimensions and the prefix order are arbitrary. The space coefficient
is absolute. Only the time coefficient depends on the radix and bank width. -/
theorem unpad_run {P : Type} (p : Series P) {b W : ℕ} (hW : 0 < W)
    (v : Fin W → P → Fin (BatchRows.groups b W) → Tree) :
    Run (unpad b W) (2*(401*(W+1))+((b+1)*372+110)+2) 995
      (.fork (stripe (Series.natural W) (fun u =>
        stripe p (fun x => stripe (Series.natural (BatchRows.groups b W)) (v u x))))
        (stripe p (fun _ => .atom false)))
      (stripe p (fun x => stripe (Series.natural b) (fun d =>
        v (BatchRows.row hW d) x (BatchRows.group hW d)))) := by
  let cols := Series.natural W
  let f (x : P) (u : Fin W) := stripe (Series.natural (BatchRows.groups b W)) (v u x)
  let x := Tree.fork (stripe cols (fun u => stripe p (fun a => f a u)))
    (stripe p (fun _ => Tree.atom false))
  let y := stripe p (stripe cols ∘ f)
  have bl : Run blendCommand (401*(W+1)) 300 x y := by
    intro env r base hr
    have h := blend_bounded cols p f env r base hr
    change BoundedFits _ _ _ _ (401*(cols.count+1)*(x.count+1)) (base+300*x.count) (300*x.count) at h
    simp only [cols,Series.count_natural] at h
    apply h.mono (Nat.mul_le_mul_left _ (show x.count+1 ≤ amount x y by simp [amount])) _ _
    all_goals dsimp only [amount]; omega
  have small : y.count ≤ x.count := by
    have e := transpose_volume cols p f
    change _ + _ = y.count + _ at e
    dsimp only [x,Tree.count]
    rw [blanks_count]
    omega
  apply join_small (u := (b+1)*372+110) (l := 394) bl _ small
  apply map_run (t := (b+1)*372) (k := 344)
  intro a
  apply numeric_series (t := 272) (k := 274)
  intro d
  exact unpadCell_run hW d (fun u => v u a)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankWires
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The inverse bank and the effective time coefficients for both adapters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

theorem unbankRaw_run {P T : Type} (p : Series P) (t : Series T) {b W : ℕ}
    (hp : 0 < p.count) (ht : 0 < t.count) (hb : 0 < b) (hW : 0 < W)
    (v : Fin W → (P × Fin (BatchRows.groups b W)) × T → Tree) :
    Run (unbank b W) (unbankTime b W) unbankSpace
      ((ruler p (Series.natural (BatchRows.groups b W)) t).fork
        (stripe (Series.natural W) (fun u => flat p (Series.natural (BatchRows.groups b W)) t (v u))))
      (flat p (Series.natural b) t
        (fun z => v (BatchRows.row hW z.1.2) ((z.1.1,BatchRows.group hW z.1.2),z.2))) := by
  let d := Series.natural b
  let g := Series.natural (BatchRows.groups b W)
  let w := Series.natural W
  let z : (P × Fin b) × T → Tree := fun a => v (BatchRows.row hW a.1.2) ((a.1.1,BatchRows.group hW a.1.2),a.2)
  let raw := stripe w (fun u => flat p g t (v u))
  let src := (ruler p g t).fork raw
  let las := nested p d t z
  let opened := stripe w (fun u => nested p g t (v u))
  let blank := stripe p (fun _ => Tree.atom false)
  have hd : 0 < d.count := by simpa [d] using hb
  have hg : 0 < g.count := by simpa [g] using groups_pos hb hW
  have first := open_run hW p g t hp hg ht v
  have second := unpad_run p hW (fun u x j => stripe t (fun k => v u ((x,j),k)))
  have m₁ : (opened.fork blank).count ≤ 11*amount src las := by
    have h := stripe_counts_le w (fun u => nested p g t (v u)) (fun u => flat p g t (v u))
      (by decide : 0 < 5) (fun u => nested_le_flat p g t hg ht (v u))
    change opened.count ≤ 5*raw.count at h
    let u : Fin W := ⟨0,hW⟩
    have blank_le : blank.count ≤ (nested p g t (v u)).count := by
      apply (show blank.count ≤ 1*(nested p g t (v u)).count from ?_).trans_eq (Nat.one_mul _)
      apply stripe_counts_le p _ _ (by decide)
      intro x
      simp only [Tree.count,Nat.one_mul]
      have hpos := (stripe g (fun j => stripe t (fun k => v u ((x,j),k)))).count_pos
      omega
    have one := stripe_entry_le w (fun j => nested p g t (v j)) u
    change _ ≤ opened.count at one
    dsimp only [amount,src,Tree.count]
    omega
  have left := first.join second m₁
  have right := flatten_run p d t hp hd ht z
  have m₂ : las.count ≤ 5*amount src (flat p d t z) := by
    have h := nested_le_flat p d t hd ht z
    change las.count ≤ 5*(flat p d t z).count at h
    dsimp only [amount]; omega
  exact left.join right m₂

private theorem prChain {X : Type} [Primcodable X] {a b k : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hk : Primrec k) :
    Primrec (fun x => chainCoeff (a x) (b x) (k x)) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) (.const 2))
    (Primrec.nat_add.comp hk (.const 1))

theorem primrec_bankTime : Primrec₂ bankTime := by
  have g : Primrec (fun x : ℕ × ℕ => BatchRows.groups x.1 x.2) := by
    simpa only [BatchRows.groups,Nat.ceilDiv_eq_add_pred_div] using
      Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
        (.const 1)) Primrec.snd
  exact (prChain (prChain (.const carveCoeff) (Primrec.nat_mul.comp (Primrec.nat_add.comp .snd (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp g (.const 1)) (.const 190)) (.const 210)))
    (.const 5)) (.const _) (.const 5)).to₂

theorem primrec_unbankTime : Primrec₂ unbankTime := by
  have tr : Primrec (fun x : ℕ × ℕ => openTime x.2) := prChain
    (Primrec.nat_mul.comp (Primrec.nat_add.comp .snd (.const 1)) (.const _)) (.const 441) (.const 1)
  have time := Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp (.const 401) (Primrec.nat_add.comp
      (Primrec.snd (α := ℕ) (β := ℕ)) (.const 1))))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) (.const 372)) (.const 110)))
    (.const 2)
  exact (prChain (prChain tr time (.const 11)) (.const _) (.const 5)).to₂

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native batch-frame calls to the compiled bank and unbank commands

The prefix view identifies a leading digit with the final coordinate of the
native prefix tape. It preserves the order of every record in each wing.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims

variable {I J : Type} {n b W : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

theorem nativeRuler_eq (k : ℕ) (i : I) : nativeRuler (b:=b) ord P G B f k i =
    send (tally (room (P i)),tally k,tally (BatchFrame.tail (b:=b) ord G B f i).count) := by
  simp only [nativeRuler,ruler,BatchFrame.outer,Series.count_natural,space]

theorem stripe_raw (k : ℕ) (i : I) (v : BatchFrame.Value (J:=J) (b:=b) P G B f k) :
    stripe (BatchFrame.rows (b:=b) ord P G B f k i) (v i) =
      flat (BatchFrame.outer P i) (Series.natural k) (BatchFrame.tail (b:=b) ord G B f i)
        (rawRecord ord P G B f k i v) :=
  (BatchFrame.view (b:=b) ord P G B f k i).packet _

theorem packet_raw (i : I)
    (v : Fin W → BatchFrame.Value (J:=J) (b:=b) P G B f (BatchRows.groups b W)) :
    let q := BatchRows.groups b W
    BatchFrame.packet ord P G B f v i = stripe (Series.natural W) (fun u =>
      flat (BatchFrame.outer P i) (Series.natural q) (BatchFrame.tail (b:=b) ord G B f i)
        (rawRecord ord P G B f q i (v u))) := by
  apply congrArg (stripe (Series.natural W))
  funext u
  exact stripe_raw ord P G B f _ i (v u)

theorem padded_raw (i : I) (hb : 0 < b) (v : BatchFrame.Value (J:=J) (b:=b) P G B f b) :
    let q := BatchRows.groups b W
    let r := rawRecord ord P G B f b i v
    BatchFrame.packet ord P G B f (BatchFrame.padded (W:=W) P G B f hb v) i =
      stripe (Series.natural W) (fun u =>
        flat (BatchFrame.outer P i) (Series.natural q) (BatchFrame.tail (b:=b) ord G B f i)
          (fun z => r ((z.1.1,BatchRows.select hb u z.1.2),z.2))) := by
  dsimp only
  rw [packet_raw]
  apply congrArg (stripe (Series.natural W))
  funext u
  apply congrArg (stripe _)
  funext a
  rcases a with ⟨⟨x,d⟩,z⟩
  simp [BatchFrame.padded,BatchFrame.view,Adopt.split,rawRecord]

theorem gather_raw (i : I) (hW : 0 < W)
    (v : Fin W → BatchFrame.Value (J:=J) (b:=b) P G B f (BatchRows.groups b W)) :
    let q := BatchRows.groups b W
    let src (u : Fin W) := rawRecord ord P G B f q i (v u)
    stripe (BatchFrame.rows (b:=b) ord P G B f b i) (BatchFrame.gather P G B f hW v i) =
      flat (BatchFrame.outer P i) (Series.natural b) (BatchFrame.tail (b:=b) ord G B f i)
        (fun z => src (BatchRows.row hW z.1.2) ((z.1.1,BatchRows.group hW z.1.2),z.2)) := by
  dsimp only
  rw [stripe_raw]
  apply congrArg (stripe _)
  funext a
  rcases a with ⟨⟨x,d⟩,z⟩
  simp [BatchFrame.gather,BatchFrame.view,Adopt.split,rawRecord]

/-- Put native records into the literal row bank, with every padding digit
chosen by the frame's native selector. -/
theorem bank_run (i : I) (hp : 0 < (BatchFrame.outer P i).count)
    (ht : 0 < (BatchFrame.tail (b:=b) ord G B f i).count) (hb : 0 < b) (hW : 0 < W)
    (v : BatchFrame.Value (J:=J) (b:=b) P G B f b) :
    Run (bank b W) (bankTime b W) bankSpace
      ((nativeRuler (b:=b) ord P G B f b i).fork
        (stripe (BatchFrame.rows (b:=b) ord P G B f b i) (v i)))
      (BatchFrame.packet ord P G B f (BatchFrame.padded (W:=W) P G B f hb v) i) := by
  rw [padded_raw,stripe_raw]
  exact bankRaw_run _ _ hp ht hb hW _

/-- Merge any processed bank using the row and quotient belonging to each
genuine leading digit of the original native layout. -/
theorem unbank_run (i : I) (hp : 0 < (BatchFrame.outer P i).count)
    (ht : 0 < (BatchFrame.tail (b:=b) ord G B f i).count) (hb : 0 < b) (hW : 0 < W)
    (v : Fin W → BatchFrame.Value (J:=J) (b:=b) P G B f (BatchRows.groups b W)) :
    Run (unbank b W) (unbankTime b W) unbankSpace
      ((nativeRuler (b:=b) ord P G B f (BatchRows.groups b W) i).fork
        (BatchFrame.packet ord P G B f v i))
      (stripe (BatchFrame.rows (b:=b) ord P G B f b i) (BatchFrame.gather P G B f hW v i)) := by
  rw [gather_raw,packet_raw]
  exact unbankRaw_run _ _ hp ht hb hW _

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical header command for the packed interchange center -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankRulers

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeROMExpose NearSquareRoot.Space

theorem command_fits : ∃ C d : ℕ, ∀ (i : Input) (W : ℕ) env deck base, DeckCap base deck →
    BoundedFits env command (pile 0 (send (input i W)) deck)
      (pile 0 (send (output i W)) deck) (C*(work d i W+1)) (base+C*(work d i W+1))
      (C*(work d i W+1)) := by
  obtain ⟨C,hr⟩ := bounded.choose_spec.choose_spec
  exact ⟨C,bounded.choose,fun i W => hr (i,W)⟩

end InterchangeROMBankRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeVerifiedAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native rectangle layouts and routing programs read from a passing certificate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port StageLedger StageRoute RectangleAtlas Support InterchangeSlots InterchangeStageLift

variable {L B H : Type} [DecidableEq L] [Fintype L] [Fintype B]
  {r : B → Rectangle L} {a m b : ℕ} (w : Catalog r a m b) (hb : 1 < b) (hw : valid w = true)

theorem diagonal (j : Fin m) (v : L) (f : ℕ) :
    ((layout w hb hw f).S j v).trans ((layout w hb hw f).T j v).symm =
      perm (querySlots a j) (querySwap a (Tower b f)) := by
  apply Equiv.ext
  intro x
  apply ((layout w hb hw f).T j v).injective
  change ((layout w hb hw f).T j v) (((layout w hb hw f).T j v).symm (((layout w hb hw f).S j v) x)) = _
  rw [Equiv.apply_symm_apply]
  change run w (Chart.label false j v) f x = run w (Chart.label true j v) f (update _ _ x)
  rw [update_querySwap]
  exact (((valid_iff hb w).mp hw).2.2 j v f x).symm

private theorem reverse_cost (z : List (Lag (Fin (a+m+a)) b)) :
    ((reverseList z).map Lag.prices).sum = (z.map Lag.prices).sum := by
  have eq : Lag.prices ∘ (Lag.rewind (J:=Fin (a+m+a)) (p:=b)) = Lag.prices := by
    funext op; cases op <;> rfl
  simp only [reverseList,List.map_map,eq,List.map_reverse,List.sum_reverse]

include hb hw in
theorem instructions_cost {I J : H → L} (v : Move r (Fin m) I J) :
    ((instructions w v).map Lag.prices).sum ≤ cap a v := by
  have cost (c : Chart r m) := (((valid_iff hb w).mp hw).1 c).2
  cases v with
  | idle => exact Nat.zero_le _
  | prepare u => exact cost (Chart.prepare u)
  | align j u => exact cost (Chart.localMap j u)
  | restore u => simpa only [instructions,reverse_cost,cap,affordable,Chart.prepare,Chart.localMap,Chart.common,Chart.label] using cost (Chart.prepare u)
  | unalign j u => simpa only [instructions,reverse_cost,cap,affordable,Chart.prepare,Chart.localMap,Chart.common,Chart.label] using cost (Chart.localMap j u)
  | gather j t =>
    rcases t with ⟨i,_ | d⟩
    · exact cost (Chart.label false j (I i))
    · exact cost (Chart.common j d.1)
  | distribute j t =>
    rcases t with ⟨i,_ | d⟩
    · simpa only [instructions,reverse_cost,cap,affordable,Chart.prepare,Chart.localMap,Chart.common,Chart.label] using cost (Chart.label true j (J i))
    · simpa only [instructions,reverse_cost,cap,affordable,Chart.prepare,Chart.localMap,Chart.common,Chart.label] using cost (Chart.common j d.1)

open IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic

theorem native_diagonal [NeZero b] (j : Fin m) (v : L) (P G B : Tape) (f : ℕ) :
    let native := extendLayout P G B (layout w hb hw f)
    let op : Lag (Fin (a+m+a)) b := .pivot (mainRank a j) (mainRank a j)
    (native.S j v).trans (native.T j v).symm =
      recreation (Equiv.refl _) P G B f [op] (by simp [op,Lag.legal]) := by
  dsimp only
  rw [extendLayout_diagonal _ _ _ _ _ _ (diagonal w hb hw j v f)]
  apply Equiv.ext
  intro x
  apply square.injective
  rw [square_extendDomain]
  exact (congrArg (fun z => (z,watcher x)) (update_querySwap f a j (chase x))).trans
    (fore (Equiv.refl _) [.pivot (mainRank a j) (mainRank a j)] (by simp [Lag.legal]) x).symm

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer contraction tests for interchange templates

The selected minor and the incidence list determine the maximum number of
recursive calls for one batch. Integer exponentiation checks its normalized
cost at the rational exponent chosen by the schedule generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.TemplateCost

open OAI.LinearAlgebra.FiniteFourier InterchangeROMRepair.Sizes Generator

open StageRoute StageLedger IntegerMultiplication.Port

/-- A passing finite catalog certifies the price used in the raw arithmetic
test for every choice of stage matrices on the given incidence table. -/
theorem bound_catalog {m a b inc : ℕ} {L H B K E : Type} [DecidableEq L]
    [Fintype L] [Fintype H] [Fintype B] [Field K] [AddCommGroup E] [Module K E]
    {r : B → Rectangle L} (w : AddressROM.Catalog r a m b) (hb : 1 < b)
    (hw : AddressROM.valid w = true) (I J : H → L) (M : Matrix H H K)
    (hinc : ∀ side v, Fintype.card (Incident r side v) ≤ inc)
    (A₀ : Fin (4*pencilOrder m) → E →+ E) (A : Fin (4*pencilOrder m) → Fin m → E →+ E) :
    let quote (op : Move r (Fin m) I J) := ((AddressROM.instructions w op).map Lag.prices).sum
    (∑ s, (rows m * basisCount m) * StageScript.cost quote (stage r I J M (A₀ s) (A s))) +
      4*m*(checkRows m * basisCount m)*Fintype.card L ≤ calls m a (Fintype.card L) (Fintype.card H) inc := by
  intro quote
  have paid (v : Move r (Fin m) I J) : quote v ≤ AddressROM.cap a v :=
    AddressROM.instructions_cost w hb hw v
  let lim := 2*(54*(a+2))*(rows m*basisCount m)*(1+inc)*(Fintype.card L+m*Fintype.card H)
  have hs (s : Fin (4*pencilOrder m)) : (rows m*basisCount m) *
      StageScript.cost quote (stage r I J M (A₀ s) (A s)) ≤ lim := by
    simpa only [lim,Fintype.card_fin] using scalar_stage_cost_le (cap:=54*(a+2)) (Fin (rows m*basisCount m)) M
      (A₀ s) (A s) quote (Nat.eq_zero_of_le_zero (paid .idle))
      (fun j e => Nat.eq_zero_of_le_zero (paid (.align j e)))
      (fun j e => Nat.eq_zero_of_le_zero (paid (.unalign j e)))
      (fun e => paid (.prepare e)) (fun e => paid (.restore e))
      (fun j t => paid (.gather j t)) (fun j t => paid (.distribute j t)) hinc
  unfold calls
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _s : Fin (4*pencilOrder m), lim := Finset.sum_le_sum fun s _ => hs s
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,lim] <;> ring

end Interchange.TemplateCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical native rectangle geometry of a verified raw template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage FlatAtlas RectangleAtlas InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

theorem rect_mask (x : Data) : TemplateMasks.MaskRepresents x.mask x.rect :=
  fun s b v => (x.rect_represents s b v).symm

theorem incident_degree (h : Valid j threshold x) (s : Bool) (v : Fin x.labels) :
    Fintype.card (StageLedger.Incident x.rect s v) ≤ x.inc := by
  rw [← TemplateMasks.degree_eq _ _ x.rect_mask]
  cases s
  · exact h.2.1.1 v v.isLt
  · exact h.2.1.2 v v.isLt

theorem good_modulus (h : Valid j threshold x) : x.modulusIndex+1 = x.p := by
  have hp := h.1.1.pos
  change x.p - 1 + 1 = x.p
  omega

theorem good_prime (h : Valid j threshold x) : Nat.Prime (x.modulusIndex+1) := good_modulus h ▸ h.1.1

theorem minor_valid (h : Valid j threshold x) [Fact (x.modulusIndex+1).Prime] :
    MinorROM.valid (rectangleMatrix (K:=ZMod (x.modulusIndex+1)) x.rect)
      ⟨rowSel h,colSel h,x.middleMatrix⟩ = true := by
  have eq := (NumericMinor.laws_iff x.labelMatrix (Raw.read x.rank x.middle) x.row x.col
    h.2.2.1.1 h.2.2.1.2.1).mp h.2.2.1
  rw [show Raw.interpret x.modulusIndex x.labels x.labels x.labelMatrix =
    rectangleMatrix x.rect from TemplateMasks.matrix_eq _ _ _ _ _ x.rect_mask] at eq
  exact eq

/-- The inverse minor and the row/column selections stored in the template give
the exact factorization required by the shared rectangle sweep. -/
theorem minor_factor (h : Valid j threshold x) [Fact (x.modulusIndex+1).Prime] :
    let A := rectangleMatrix (K:=ZMod (x.modulusIndex+1)) x.rect
    A.submatrix id (colSel h) * x.middleMatrix * A.submatrix (rowSel h) id = A :=
  ((MinorROM.valid_iff _ _).mp (minor_valid h)).2.2.2

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native coordinate and word semantics of selected template chart slots -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data
open InterchangeROMStage InterchangeSpectralRequest InterchangeSlots StageRoute RectangleAtlas Support
  IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Port

variable {j threshold : ℕ} {x : Data}

theorem lookup_price (h : Valid j threshold x) (v : (roleRealization h).NativeMove) :
    Opcode.price (lookup x.chart ((roleRealization h).operand v)) =
      ((AddressROM.instructions (catalog h) v).map Lag.prices).sum := by
  rw [lookup_operand,Opcode.price_encode]

open _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.Frame (swapAt_twice)
open _root_.OAI.Computability.NearSquareRoot.Interchange.RectangleAtlas.Frame (chase_swapAt)

/-- The verified atlas's native pullback exchanges the indicated coordinate
and preserves every spectator field. -/
theorem native_pull (h : Valid j threshold x) [NeZero x.b] (q : Fin x.m) (v : Fin x.labels)
    (P G S : Tape) (f : ℕ) (z : Keys P G S (Fin (x.a+x.m+x.a)) (Block x.b f)) :
    let D := nativeLayout h P G S f
    (D.S q v).symm (D.T q v z) = swapAt (mainRank x.a q) z := by
  let D := nativeLayout h P G S f
  let σ := (D.S q v).trans (D.T q v).symm
  have out (y : Keys P G S (Fin (x.a+x.m+x.a)) (Block x.b f)) : σ y = swapAt (mainRank x.a q) y := by
    have eq := congrArg (fun e : Equiv.Perm _ => e y)
      (AddressROM.native_diagonal (catalog h) (radix_gt_one h) (catalog_valid h) q v P G S f)
    apply eq.trans
    apply square.injective
    exact (fore (Equiv.refl _) [.pivot (mainRank x.a q) (mainRank x.a q)] (by simp [Lag.legal]) y).trans
      (congrArg (fun u => (u,watcher y)) (chase_swapAt (mainRank x.a q) y))
  change σ.symm z = _
  apply σ.injective
  rw [Equiv.apply_symm_apply,out,swapAt_twice]

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Verified native repair of an arbitrary-width packet using a selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data
open InterchangeROMRepair InterchangeSpectralFibre InterchangeROMRepair.Physical
  StageScript IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip.Dims Space
  InterchangeROM

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}

theorem half_eq (h : Valid j threshold x) : 2*x.half = 1 :=
  Raw.halfCode_spec (good_prime h) (by rw [good_modulus h]; exact h.1.2.1)

theorem spec_accepts (h : Valid j threshold x) : accepts x.spec (Sizes.pencilOrder x.m) x.half = true :=
  (Raw.valid_iff ..).mp h.2.2.2.2.1

variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

theorem schedule_payload (h : Valid j threshold x) (data : x.Wide P G S f D) :
    schedule x.spec x.half (flags ∘ Prod.fst) (lift (directions false x.half))
      (lift (directions true x.half)) ((stagePayload h)^[Sizes.pencilOrder x.m]) data =
        swapPayload data := by
  exact schedule_payload_of_pull (rowSel h) (colSel h) (nativeLayout h P G S f)
    (fun q v z => native_pull h q v P G S f z) x.middleMatrix (minor_factor h) x.spec _ x.half (half_eq h)
    (spec_accepts h) data

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamilyGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sizes of the center bank selected by the effective atlas search -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open Interchange InterchangeROMRepair InterchangeAddress

theorem bank_width (x : Template.Data) : x.labels * Raw.rowCount x.m = x.width := by
  unfold Template.Data.width Raw.rowCount TemplateCost.width
  ac_rfl

theorem legal_width {j t : ℕ} {x : Template.Data} (h : Template.Data.Valid j t x) :
    3 ≤ x.labels * Raw.rowCount x.m ∧ x.labels * Raw.rowCount x.m ≤ x.b := by
  obtain ⟨_,_,_,_,less,hm,labels,_,_⟩ := h.1
  have leading : 3 ≤ 2^x.m := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hm)
  have order : 0 < (Sizes.pencilOrder x.m)^(Sizes.clockDigits x.m) := by
    unfold Sizes.pencilOrder
    positivity
  have basis : 0 < Sizes.basisCount x.m := by unfold Sizes.basisCount; positivity
  exact ⟨(((leading.trans (Nat.le_mul_of_pos_right _ order)).trans
    (Nat.le_mul_of_pos_right _ basis)).trans (Nat.le_mul_of_pos_left _ labels)),
    (bank_width x).le.trans less.le⟩

theorem modulus {j t : ℕ} {x : Template.Data} (h : Template.Data.Valid j t x) :
    x.modulusIndex + 1 = x.p := by
  have odd := h.1.2.1
  unfold Template.Data.modulusIndex
  omega

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersBuffers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical sizes of the unbanked and grouped center packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeROMExpose

private theorem strip_count {A : Type} (i : Input) (s : Series A) (k cell : ℕ)
    (v : A → Tree) (hs : s.count ≤ i.req.rows.count)
    (small : ∀ x, (v x).count ≤ cell*(i.req.recordWidth+1)) :
    (stripe s v).count ≤ (cell+2)*(localMass i.req k+1) := by
  let N := i.req.rows.count
  let L := i.req.recordWidth
  let V := localMass i.req k+1
  have p : 1 ≤ (i.req.header.count+1)^k := Nat.one_le_pow _ _ (by omega)
  have occupied : N*(L+1) ≤ V := by
    apply (Nat.mul_le_mul_left N (Nat.add_le_add_left p L)).trans
    exact Nat.le_succ _
  have occupied' : s.count*(L+1) ≤ V := (Nat.mul_le_mul_right _ hs).trans occupied
  have r1 : s.count ≤ V := (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans occupied'
  have bnd := stripe_size s v _ small
  have vpos : 1 ≤ V := Nat.succ_pos _
  have cs := Nat.mul_le_mul_left cell occupied'
  change _ ≤ (cell+2)*V
  change (stripe s v).count ≤ s.count*(cell*(L+1)+1)+1 at bnd
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at bnd
  rw [Nat.add_mul]; omega

theorem buffers (i : Input) (W k cell : ℕ) (hW : 3 ≤ W) (hw : W ≤ i.b)
    (small : ∀ j, (i.req.contents j).count ≤ cell*(i.req.recordWidth+1)) :
    let V := localMass i.req k+1
    (∀ ψ, (stripe (centerRows i) (centerValues i ∘ ψ)).count ≤ bufferCost W cell*V) ∧
    ∀ σ, (stream i W σ).count ≤ bufferCost W cell*V := by
  intro V
  have z : 1 ≤ V := Nat.succ_pos _
  have bound : cell+2 ≤ bufferCost W cell :=
    (show cell+2 ≤ cell+3 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  constructor
  · intro ψ
    exact (strip_count i _ k cell _ (row_counts i).2.2.le (fun _ => small _)).trans
      (Nat.mul_le_mul_right _ bound)
  · intro σ
    have shrink := (grouped_counts i W hW hw).1
    have one (u : Fin W) : (stripe (groupedRows i W) (paddedRow i u ∘ σ)).count ≤ (cell+2)*V :=
      strip_count i _ k cell _ (by omega) (fun _ => small _)
    have total := stripe_size (Series.natural W) _ _ one
    rw [Series.count_natural] at total
    change (stream i W σ).count ≤ _ at total
    apply total.trans
    have le : (cell+2)*V+1 ≤ (cell+3)*V := by rw [show (cell+3)*V=(cell+2)*V+V by ring]; omega
    have oneMore : 1 ≤ (cell+3)*V := z.trans (Nat.le_mul_of_pos_left _ (by omega))
    change _ ≤ (W+2)*(cell+3)*V
    rw [Nat.mul_assoc,Nat.add_mul W 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left W le) (by omega)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted wiring for the physical row split and merge

The original center header is retained across the grouped stage. Its grouped
version goes to the cubic stage. Each endpoint regenerates its unary rulers
from the center header and the finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter.Wire

open IntegerMultiplication IntegerMultiplication.Code KernelEffectiveFamily GeneratorSyntax
  CommonRegisters InterchangeROM Space Filter

private theorem underTag {env : Env} {c : Cmd} {x y : Tree} {t : ℕ} (tag : Tree)
    (run : LocalFits env c x y t) :
    LocalFits env (rightCmd c) (.fork tag x) (.fork tag y) (84*tag.count+t+11) := by
  intro d base live
  have left := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) tag env (pile 0 x d)
  have right := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) tag env (pile 0 y d)
  rw [pile_comm 1 _ d 0 _ (by decide)] at left right
  have middle := run (pile 1 tag d) _ (live.pile 1 tag)
  exact (fits_pair (left.join (middle.join (right.join (fits_pack ..))))).mono (by omega)

private theorem fits_prefix (W b n : ℕ) (rulers : Cmd) (tag data : Tree) (out : Rulers)
    (rt : ℕ) (env : Env)
    (run : LocalFits env rulers (.fork (template W b n) tag) (send out) rt) :
    LocalFits env (prefixCmd W b n rulers) (.fork tag data) (.fork (send out) (.fork tag data))
      (dup_easy.choose_spec.choose*(size (tag,data)+1)+5*(template W b n).count+rt+20) := by
  intro deck base live
  let saved := pile 0 (.fork tag data) deck
  have left := ((Task.fits_prepare 0 (template W b n) env (pile 0 tag saved)).join
    (fits_pack (template W b n) tag saved 0 env)).join (run saved _ (live.pile 0 (.fork tag data)))
  have formed := fits_pair (c:=fun _ => .pass) (left.join (fits_pack (send out) (.fork tag data) deck 0 env))
  exact ((dup_easy.choose_spec.choose_spec (tag,data) env deck).join formed).mono (by omega)

/-- The split and compact-header generator contribute their actual clocks
once. The overhead scans only their local trees. -/
theorem fits_bank : ∃ K : ℕ, ∀ W b n rulers split tag raw banked (out : Rulers) rt bt env,
    LocalFits env rulers (.fork (template W b n) tag) (send out) rt →
    LocalFits env split (.fork out.1 raw) banked bt →
    LocalFits env (bank W b n rulers split) (.fork tag raw) (.fork tag (.fork out.2.2 banked))
      (K*work tag raw out W b n+rt+bt) := by
  let D := dup_easy.choose_spec.choose
  let E := enter_easy.choose_spec.choose
  refine ⟨4*D+5*E+250,?_⟩
  intro W b n rulers split tag raw banked out rt bt env rr rs deck base live
  have start := fits_prefix W b n rulers tag raw out rt env rr
  have next := enter_easy.choose_spec.choose_spec (out,tag,raw) env
  have outer := underTag tag (underTag out.2.2 rs) deck base live
  apply (((start deck base live).join (next deck)).join outer).mono
  have hs : out.2.2.count ≤ size out := by change out.2.2.count ≤ out.1.count+(out.2.1.count+out.2.2.count+1)+1; omega
  let M := work tag raw out W b n
  have x : size (tag,raw)+1 ≤ 4*M := by change tag.count+raw.count+1+1 ≤ 4*(tag.count+raw.count+size out+(template W b n).count+1); omega
  have y : size (out,tag,raw)+1 ≤ 5*M := by change (size out + (tag.count + raw.count + 1) + 1 + 1) ≤ 5*(tag.count+raw.count+size out+(template W b n).count+1); omega
  have dx := Nat.mul_le_mul_left D x
  have ey := Nat.mul_le_mul_left E y
  change D*_+_+rt+20 + E*_+2 + _+2 ≤ (4*D+5*E+250)*M+rt+bt
  rw [Nat.add_mul,Nat.add_mul]
  rw [show 4*D*M=D*(4*M) by ring,show 5*E*M=E*(5*M) by ring]
  dsimp [M,work] at *; omega

theorem fits_unbank : ∃ K : ℕ, ∀ W b n rulers merge tag grouped banked flat (out : Rulers) rt bt env,
    LocalFits env rulers (.fork (template W b n) tag) (send out) rt →
    LocalFits env merge (.fork out.2.1 banked) flat bt →
    LocalFits env (unbank W b n rulers merge) (.fork tag (.fork grouped banked)) (.fork tag flat)
      (K*work tag (.fork grouped banked) out W b n+rt+bt) := by
  let D := dup_easy.choose_spec.choose
  let E := leave_easy.choose_spec.choose
  refine ⟨4*D+5*E+250,?_⟩
  intro W b n rulers merge tag grouped banked flat out rt bt env rr rs deck base live
  have start := fits_prefix W b n rulers tag (.fork grouped banked) out rt env rr
  have next := leave_easy.choose_spec.choose_spec (out,tag,grouped,banked) env
  have outer := underTag tag rs deck base live
  apply (((start deck base live).join (next deck)).join outer).mono
  let M := work tag (.fork grouped banked) out W b n
  have x : size (tag,Tree.fork grouped banked)+1 ≤ 4*M := by change tag.count+(grouped.count+banked.count+1)+1+1 ≤ 4*(tag.count+(grouped.count+banked.count+1)+size out+(template W b n).count+1); omega
  have y : size (out,tag,grouped,banked)+1 ≤ 5*M := by change size out+(tag.count+(grouped.count+banked.count+1)+1)+1+1 ≤ 5*(tag.count+(grouped.count+banked.count+1)+size out+(template W b n).count+1); omega
  have dx := Nat.mul_le_mul_left D x
  have ey := Nat.mul_le_mul_left E y
  change D*_+_+rt+20 + E*_+2 + _+2 ≤ (4*D+5*E+250)*M+rt+bt
  rw [Nat.add_mul,Nat.add_mul]
  rw [show 4*D*M=D*(4*M) by ring,show 5*E*M=E*(5*M) by ring]
  dsimp [M,work] at *; omega

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native accounting for the center bank's emitted wiring -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter.Wire

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom Space InterchangeAddress InterchangeROMExpose InterchangeROMRecursion
  InterchangeROMBankRulers

private theorem input_poly : Dom scale fun x : Input × ℕ => size (input x.1 x.2) := by
  have base := Dom.base scale
  have hspec : Dom scale (fun x => size (InterchangeROMExpose.template x.1)) := by
    apply ((Dom.const scale 5).mul (base.add (Dom.const scale 5))).mono
    intro x
    change (size (tally x.1.b)+size (tally x.1.n)+1)+x.1.req.header.count+1 ≤ _
    simp only [size_tally,tally_length]
    dsimp [scale]; omega
  obtain ⟨k,C,h⟩ := header_budget
  have center : Dom scale (fun x => size (centerHeader x.1)) :=
    ((Dom.const scale C).mul ((hspec.add (Dom.const scale 1)).pow k)).mono
      fun x => (Nat.le_add_left _ _).trans (h x.1)
  have parameters : Dom scale (fun x => (template x.2 x.1.b x.1.n).count) := by
    apply ((Dom.const scale 5).mul (base.add (Dom.const scale 5))).mono
    intro x
    change size (tally x.2,tally x.1.b,tally x.1.n) ≤ _
    simp only [size_prod,size_tally,tally_length]
    dsimp [scale]; omega
  exact (parameters.add center).add (Dom.const scale 1)

/-- Both the complete return value of the ruler generator and its running
time fit the native local mass. The exponent is common to all templates. -/
theorem ruler_cost : ∃ k C : ℕ, ∀ i W,
    let A := C*(W+i.b+i.n+1)^k*(localMass i.req k+1)
    size (out i W) ≤ A ∧ (template W i.b i.n).count+size (centerHeader i)+1 ≤ A ∧
    ∀ env, LocalFits env InterchangeROMBankRulers.command (send (input i W)) (send (out i W)) A := by
  obtain ⟨J,d,run⟩ := command_fits
  let h := input_poly.add (Dom.const scale 1)
  obtain ⟨k,C,poly⟩ := h.add (h.pow d)
  refine ⟨k,(J+1)*(C+2),?_⟩
  intro i W A
  let Q := (W+i.b+i.n+1)^k
  let H := (i.req.header.count+1)^k
  let V := localMass i.req k+1
  have enough : (scale (i,W)+1)^k ≤ Q*H := by
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    dsimp [scale,Q,H]
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega
  have bound : (size (input i W)+1)+(size (input i W)+1)^d ≤ C*(Q*H) :=
    (poly (i,W)).trans (Nat.mul_le_mul_left _ enough)
  have Npos : 0 < i.req.rows.count :=
    (Nat.pow_pos (a:=2) (by decide)).trans_le (i.req.pow_digits_le i.radix i.valid)
  have Hpos : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have Qpos : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have Hv : H ≤ V := by
    change H ≤ i.req.rows.count*(i.req.recordWidth+H)+1
    have h := Nat.le_mul_of_pos_left (i.req.recordWidth+H) Npos
    omega
  have Nv : i.req.rows.count+1 ≤ V :=
    Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (by change 0 < i.req.recordWidth+H; omega))
  have qv : V ≤ Q*V := Nat.le_mul_of_pos_left _ Qpos
  have bnd := bound.trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_left Q Hv))
  have ready : InterchangeROMBankRulers.work d i W+1 ≤ (C+2)*(Q*V) := by
    change i.req.rows.count+(size (input i W)+1)^d+1 ≤ (C+2)*(Q*V)
    rw [Nat.add_mul]; omega
  have mono := Nat.mul_le_mul_left (J+1) ready
  have eq : (J+1)*((C+2)*(Q*V)) = A := by dsimp only [A,Q,V] <;> ring
  rw [eq] at mono
  have time : J*(InterchangeROMBankRulers.work d i W+1) ≤ A :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans mono
  obtain ⟨_,_,proof⟩ := run i W [] (fun _ => []) 0 (by intro j; rfl)
  have finish := proof.finish 0
  simp only [Schoolbook.letters_pile_empty,Schoolbook.raw_zero,Tree.spell_length,Nat.zero_add] at finish
  have pay : (C+2)*(Q*V) ≤ A := eq ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
  refine ⟨finish.trans time,?_,fun env deck base hd => (run i W env deck base hd).fits.mono time⟩
  change size (input i W) ≤ A
  exact ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans bnd)).trans <|
    ((Nat.mul_le_mul_right _ (show C ≤ C+2 by omega)).trans pay)

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named entry and return commands for the native grouped center -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax InterchangeROMExpose InterchangeROMRecursion InterchangeAddress Space

attribute [local irreducible] InterchangeROMBank.bank InterchangeROMBank.unbank
  InterchangeROMBankRulers.command Wire.bank Wire.unbank

theorem computable_wireCost {A : Type} [Primcodable A] (K C k : ℕ) {W b n data : A → ℕ}
    (hw : Computable W) (hb : Computable b) (hn : Computable n) (hd : Computable data) :
    Computable (fun x => wireCost K C k (W x) (b x) (n x) (data x)) := by
  let add {f g : A → ℕ} (a : Computable f) (c : Computable g) := Primrec.nat_add.to_comp.comp a c
  let mul {f g : A → ℕ} (a : Computable f) (c : Computable g) := Primrec.nat_mul.to_comp.comp a c
  have charges := add (add (add (Computable.const K) (InterchangeROMBank.primrec_bankTime.to_comp.comp hb hw))
    (InterchangeROMBank.primrec_unbankTime.to_comp.comp hb hw)) (.const 2)
  have wbn := add (add (add hw hb) hn) (Computable.const 1)
  have pwr (e : ℕ) : Computable fun x => (W x+b x+n x+1)^e := by
    induction e with
    | zero => simpa only [pow_zero] using (Computable.const (α:=A) 1)
    | succ e ih => simpa only [pow_succ] using mul ih wbn
  exact mul charges (mul (.const 8) (add (add (mul (.const C) (pwr k)) hd) (.const 2)))

private theorem wireAt {X : Type} (j : Job X) (parent c : Cmd) {u v : Tree} {t K : ℕ}
    (h : ∀ env, Wire.LocalFits env c u v t) (ht : t+u.count ≤ K) :
    At parent c j [] [] u v K 0 0 := by
  apply At.local_run
  intro env deck base hd
  exact (BoundedFits.of_fits (h _ deck base hd) (cap:=base+K) (depth:=K)
    (fun i => by have := hd.pile 0 u i; omega) (by omega)).mono (by omega) le_rfl le_rfl

/-- If both flat and grouped buffers occupy at most the indicated multiple
of the native volume, entry and return fit one computably priced local step.
The bounds apply to the emitted commands under the actual recursive binder. -/
theorem priced_wires : ∃ k C K : ℕ, ∀ (i : Input) (W data : ℕ) (flat banked changed back : Tree),
    let tag := send (centerHeader i)
    let out := Wire.out i W
    let volume := localMass i.req k+1
    let price := wireCost K C k W i.b i.n data*volume
    flat.count ≤ data*volume → banked.count ≤ data*volume →
    changed.count ≤ data*volume → back.count ≤ data*volume →
    InterchangeROMBank.Run (InterchangeROMBank.bank i.b W) (InterchangeROMBank.bankTime i.b W)
      InterchangeROMBank.bankSpace (.fork out.1 flat) banked →
    InterchangeROMBank.Run (InterchangeROMBank.unbank i.b W) (InterchangeROMBank.unbankTime i.b W)
      InterchangeROMBank.unbankSpace (.fork out.2.1 changed) back →
    ∀ parent, At parent (entry W i.b i.n) (Request.job i.b) [] [] (.fork tag flat)
      (.fork tag (.fork out.2.2 banked)) price 0 0 ∧
      At parent (leave W i.b i.n) (Request.job i.b) [] [] (.fork tag (.fork out.2.2 changed))
        (.fork tag back) price 0 0 := by
  obtain ⟨k,C,ruler⟩ := Wire.ruler_cost
  obtain ⟨E,head⟩ := Wire.fits_bank
  obtain ⟨L,tail⟩ := Wire.fits_unbank
  let K := max E L
  refine ⟨k,C,K,?_⟩
  intro i W data flat banked changed back tag out vol price hf hb hc hback enter exit parent
  let a := C*(W+i.b+i.n+1)^k
  obtain ⟨hs,hp,hr⟩ := ruler i W
  change size out ≤ a*vol at hs
  change (Wire.template W i.b i.n).count+tag.count+1 ≤ a*vol at hp
  have tags : out.1.count+out.2.1.count+out.2.2.count ≤ size out := by
    change _ ≤ out.1.count+(out.2.1.count+out.2.2.count+1)+1; omega
  let B := 8*(a+data+2)*vol
  have vs : 1 ≤ vol := Nat.succ_pos _
  have expand : B = 8*(a*vol+data*vol+2*vol) := by dsimp [B] <;> ring
  have checks : Wire.work tag flat out W i.b i.n ≤ B ∧
      Wire.work tag (.fork out.2.2 changed) out W i.b i.n ≤ B ∧
      InterchangeROMBank.amount (.fork out.1 flat) banked ≤ B ∧
      InterchangeROMBank.amount (.fork out.2.1 changed) back ≤ B ∧
      a*vol+(.fork tag flat : Tree).count ≤ B ∧ a*vol+(.fork tag (.fork out.2.2 changed) : Tree).count ≤ B := by
    rw [expand]
    dsimp only [Wire.work,InterchangeROMBank.amount,Tree.count]; omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := checks
  let t := InterchangeROMBank.bankTime i.b W
  let u := InterchangeROMBank.unbankTime i.b W
  have ep : E * Wire.work tag flat out W i.b i.n ≤ K*B :=
    Nat.mul_le_mul (le_max_left ..) h1
  have lp : L * Wire.work tag (.fork out.2.2 changed) out W i.b i.n ≤ K*B :=
    Nat.mul_le_mul (le_max_right ..) h2
  have sum : price = K*B+t*B+u*B+2*B := by
    change (K+t+u+2)*(8*(a+data+2))*vol = _
    dsimp [B] <;> ring
  constructor
  · apply wireAt _ _ _ (fun env => head W i.b i.n _ _ tag flat banked out _ _ env (hr env)
      (fun d base live => (enter env d base live).fits))
    have := Nat.mul_le_mul_left t h3
    rw [sum]; change E*_+a*vol+t*_+_ ≤ _; omega
  · apply wireAt _ _ _ (fun env => tail W i.b i.n _ _ tag out.2.2 changed back out _ _ env (hr env)
      (fun d base live => (exit env d base live).fits))
    have := Nat.mul_le_mul_left u h4
    rw [sum]; change L*_+a*vol+u*_+_ ≤ _; omega

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Banking and unbanking the exact exposed native rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeAddress.Request InterchangeROMExpose InterchangeROMRecursion
  InterchangeSpectralFibre

private theorem header_eq (i : Input) (k : ℕ) :
    InterchangeROMBank.nativeRuler (b:=i.b) (ord i) (axisP i) (axisG i) (axisB i) (axisF i) k () =
      send (InterchangeROMBankRulers.cutTriple i k) := by
  rw [InterchangeROMBank.nativeRuler_eq]
  exact congrArg (fun n => send (tally (room i.req.before),tally k,tally n))
    (InterchangeROMBankRulers.tailFactor_eq i).symm

/-- Before the cubic core, the original center header is parked outside a
packet of grouped rows with their corrected header. The return adapter uses
the same original header and restores the permuted native row order. -/
theorem native_wires : ∃ k C K : ℕ, ∀ {a m b : ℕ} (q : Request b) (hb : 2 ≤ b)
    (hn : 0 < a+m+a) (hw : a+m+a < q.width) (ok : q.Admissible) (W cell : ℕ)
    (_ : 3 ≤ W) (_ : W ≤ b) (_ : ∀ j, (q.contents j).count ≤ cell*(q.recordWidth+1)),
    let i := InterchangeROMStars.frame a m q hb hn hw ok
    let tag := send (centerHeader i)
    let head := send (groupedHeader i W)
    let op : key i W → key i W := swapMain (OuterReserves.main a m)
    let price := wireCost K C k W b i.n (bufferCost W cell)*(localMass q k+1)
    ∀ parent, At parent (entry W b i.n) (job b) [] [] (.fork tag (centerPayload i))
      (.fork tag (.fork head (stream i W id))) price 0 0 ∧
      At parent (leave W b i.n) (job b) [] [] (.fork tag (.fork head (stream i W op)))
        (.fork tag (InterchangeROMStars.afterMain a m q hb hn hw ok)) price 0 0 := by
  obtain ⟨k,C,K,checked⟩ := priced_wires
  refine ⟨k,C,K,?_⟩
  intro a m b q hb hn hw ok W cell hW hWb small i tag head op price
  have hp : 0 < (BatchFrame.outer (axisP i) ()).count := by
    rw [BatchFrame.outer,space]
    exact wide _ (InterchangeROMBankRulers.prefix_solid i)
  have ht : 0 < (BatchFrame.tail (b:=i.b) (ord i) (axisG i) (axisB i) (axisF i) ()).count := by
    rw [← InterchangeROMBankRulers.tailFactor_eq i]
    exact wide _ (InterchangeROMBankRulers.tailFactors_solid i)
  let hb' := (show 0 < i.b from by have := i.radix; omega)
  let hW' := (show 0 < W from by omega)
  have split := InterchangeROMBank.bank_run (b:=i.b) (W:=W) (ord i) (axisP i) (axisG i)
    (axisB i) (axisF i) () hp ht hb' hW' (fun _ => centerValues i)
  have merge := InterchangeROMBank.unbank_run (b:=i.b) (W:=W) (ord i) (axisP i) (axisG i)
    (axisB i) (axisF i) () hp ht hb' hW' (fun u _ => paddedRow i u ∘ op)
  rw [header_eq] at split merge
  rw [gather_main q hb hn hw ok hW'] at merge
  obtain ⟨f,g⟩ := buffers i W k cell hW hWb small
  exact checked i W (bufferCost W cell) (centerPayload i) (stream i W id) (stream i W op)
    (InterchangeROMStars.afterMain a m q hb hn hw ok) (f id) (g id) (g op)
    (f (swapMain (OuterReserves.main a m))) split merge

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two generated bank adapters of the selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax Interchange InterchangeAddress InterchangeAddress.Request
  InterchangeROMExpose InterchangeROMRepair InterchangeROMRecursion InterchangeSpectralFibre

private theorem sizes : Computable rows ∧ Computable slots := by
  have m := (Template.Data.primrec_header 2).to_comp
  have a := (Template.Data.primrec_header 3).to_comp
  exact ⟨Primrec.nat_mul.to_comp.comp (Template.Data.primrec_header 4).to_comp
    (Raw.primrec_rowCount.to_comp.comp m), Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp a m) a⟩

/-- Both endpoint commands share an absolute polynomial degree. Their common
coefficient is computed from the template before the request is read. -/
theorem template_wires : ∃ (k : ℕ) (charge : Template.Data → ℕ), Computable charge ∧
    ∀ {j t : ℕ} (x : Template.Data) (h : Template.Data.Valid j t x) (q : Request x.b)
      (ok : Packed (@value (x.modulusIndex+1)) q) (hw : positions x.a x.m < q.width) (parent : Cmd),
    let i := InterchangeROMStars.frame x.a x.m q h.1.2.2.1.two_le (by have := h.1.2.2.2.2.2.1; omega) hw ok.1
    let W := x.labels*Raw.rowCount x.m
    let tag := send (centerHeader i)
    let head := send (groupedHeader i W)
    let op : key i W → key i W := swapMain (OuterReserves.main x.a x.m)
    At parent (templateEnter x) (job x.b) [] [] (.fork tag (centerPayload i)) (.fork tag (.fork head (stream i W id)))
      (charge x*(localMass q k+1)) 0 0 ∧
    At parent (templateLeave x) (job x.b) [] [] (.fork tag (.fork head (stream i W op)))
      (.fork tag (InterchangeROMStars.afterMain x.a x.m q i.radix i.slots hw ok.1)) (charge x*(localMass q k+1)) 0 0 := by
  obtain ⟨k,C,K,run⟩ := native_wires
  let cell (x : Template.Data) := 2*(x.modulusIndex+1)+3
  let data (x : Template.Data) := bufferCost (rows x) (cell x)
  let charge (x : Template.Data) := wireCost K C k (rows x) x.b (slots x) (data x)
  have digit : Computable cell := by
    have p := (Template.Data.primrec_header 0).to_comp
    have modIndex := Primrec.nat_sub.to_comp.comp p (Computable.const 1)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (.const 2) (Primrec.succ.to_comp.comp modIndex)) (.const 3)
  have count : Computable data := Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp sizes.1 (.const 2))
    (Primrec.nat_add.to_comp.comp digit (.const 3))
  refine ⟨k,charge,computable_wireCost K C k sizes.1 (Template.Data.primrec_header 1).to_comp sizes.2 count,?_⟩
  intro j t x h q ok hw parent i W tag head op
  exact run q i.radix i.slots hw ok.1 W (cell x) (InterchangeROMFamily.legal_width h).1
    (InterchangeROMFamily.legal_width h).2 (fun k => record_size (ok.2.2 k)) parent

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterHeaderGrowth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additive growth of the grouped center header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic
  InterchangeROMExpose InterchangeAddress InterchangeFrame

theorem computable_overhead {X : Type} [Primcodable X] {b n : X → ℕ}
    (hb : Computable b) (hn : Computable n) : Computable (fun x => overhead (b x) (n x)) :=
  Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (.const 4) (Primrec.succ.to_comp.comp hb)) hn

private theorem shape_cat (p s : Tape) :
    size (shape (p ++ s)) + 1 = size (shape p) + size (shape s) := by
  simpa only [shape,List.map_append] using size_append_right (shape p) (shape s)

private theorem field_size (b t : ℕ) : size (shape (field b t)) = 2 * (b+1) * t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [field,shape_cons,size_cons,size_tally,tally_length,ih]
    ring

/-- Bank grouping retains every incoming spectator and adds only the grouped
prefix digit, the leading digit on the second wing, and two copies of the
short trailing remainder. -/
theorem grouped_header_growth (i : Input) (W : ℕ) (hW : 3 ≤ W) (_hw : W ≤ i.b) :
    size (groupedHeader i W) ≤ i.req.header.count + overhead i.b i.n := by
  let g := BatchRows.groups i.b W
  let t := rem i
  have hg : g ≤ i.b :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < W)).2 (Nat.le_mul_of_pos_left _ (by omega))
  have ht : t+1 ≤ i.n := Request.tail_lt _ i.slots
  have hf : f i ≤ i.req.width :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hbudget := Nat.mul_le_mul_left (4*(i.b+1)) ht
  rw [Nat.mul_add,Nat.mul_one] at hbudget
  have p := shape_cat i.req.before [g]
  have g1 := shape_cat i.req.between (field i.b 1)
  have g2 := shape_cat (field i.b t) (i.req.between ++ field i.b 1)
  have s := shape_cat (field i.b t) i.req.after_
  have sg : size (shape [g]) = 2*(g+1)+1 := by simpa only [Nat.mul_one,field] using field_size g 1
  rw [sg] at p
  rw [field_size] at g1 s g2
  change size (tally (f i), shape (i.req.before ++ [g]),
      shape (field i.b t ++ (i.req.between ++ field i.b 1)),shape (field i.b t ++ i.req.after_)) ≤
    size (tally i.req.width,shape i.req.before,shape i.req.between,shape i.req.after_) + 4*(i.b+1)*i.n
  simp only [size_prod,size_tally,tally_length]
  simp only [Nat.mul_one] at g1
  have double : 4*(i.b+1)*t = 2*(i.b+1)*t + 2*(i.b+1)*t := by ring
  omega

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive charges of the selected, decoded rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage InterchangeROMRepair StageScript

variable {j threshold : ℕ} {x : Data}

/-- The four predictors and the four check-bank spectral sweeps together fit
the numerical recursive charge stored in the template. -/
theorem predictor_charge (h : Valid j threshold x) [Fact (x.modulusIndex+1).Prime] :
    (4*Sizes.pencilOrder x.m) * (Raw.rowCount x.m * cost (wordPrice h) (predictorStage h)) +
      4*x.m*Raw.checkCount x.m*x.labels ≤ x.calls := by
  let A₀ (_ : Fin (4*Sizes.pencilOrder x.m)) := mixerMap x.spec.base
  let A (_ : Fin (4*Sizes.pencilOrder x.m)) (q : Fin x.m) := mixerMap (x.spec.term q)
  have charge := TemplateCost.bound_catalog (K:=x.Ground) (E:=x.WideIndex → x.Ground) (catalog h) (radix_gt_one h) (catalog_valid h)
    (rowSel h) (colSel h) x.middleMatrix (incident_degree h) A₀ A
  have eq : wordPrice h =
      fun op => ((AddressROM.instructions (catalog h) op).map IntegerMultiplication.Port.Lag.prices).sum :=
    funext (lookup_price h)
  simp only [eq,predictorStage,stageBank,A₀,A,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,Raw.rowCount,Raw.checkCount,calls] at charge ⊢
  convert charge using 1
  all_goals try with_reducible_and_instances rfl
  simp only [StageRoute.stage,StageRoute.partials,StageRoute.mix,StageRoute.scatter,StageRoute.collect,
    cost_seq,cost_route,cost_table]
  rfl

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolume
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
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

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterMass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-width allowance for the grouped cubic bank

The clock of the emitted repair program may enlarge its *local accounting width* by
a fixed power of the grouped header size. Each transmitted child still uses the
parent's physical record width. Both volume formulas below retain the chosen degree.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code InterchangeAddress
  InterchangeROMExpose InterchangeROMRecursion InterchangeROMStageVolume

private theorem row_bound {b : ℕ} (q : Request b) (e : ℕ) (hdr : InterchangeROMAddress.Header)
    {N F : ℕ} (rows : N ≤ q.rows.count) (pos : 0 < q.rows.count)
    (growth : size hdr + 1 ≤ F*(q.header.count+1)) :
    Interchange.Template.Data.rowMass e hdr N q.recordWidth ≤
      (2*(F^e+2))*localMass q e := by
  let T := (q.header.count+1)^e
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hp : (size hdr+1)^e ≤ F^e*T := by
    simpa only [Nat.mul_pow,T] using Nat.pow_le_pow_left growth e
  have width : q.recordWidth + 1 + (size hdr+1)^e ≤ (F^e+2)*(q.recordWidth+T) := by
    have h := Nat.mul_le_mul_left (F^e) (show T ≤ q.recordWidth+T by omega)
    rw [Nat.add_mul]
    omega
  have count : N+1 ≤ 2*q.rows.count := by omega
  calc
    _ ≤ (2*q.rows.count)*((F^e+2)*(q.recordWidth+T)) := Nat.mul_le_mul count width
    _ = _ := by dsimp [localMass,T] <;> ring

/-- The ordinary stage volume and enlarged repair volume are both bounded by
the same move clock. The positive degree pays the independent header term. -/
private theorem enlarged_le_row (e : ℕ) (he : 1 ≤ e)
    (hdr : InterchangeROMAddress.Header) (N w : ℕ) :
    mass (send hdr) N (w+(size hdr+1)^e) ≤ Interchange.Template.Data.rowMass e hdr N w := by
  have power : size hdr+1 ≤ (size hdr+1)^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < size hdr+1) he
  change size hdr+N*(w+(size hdr+1)^e+1)+1 ≤ (N+1)*(w+1+(size hdr+1)^e)
  rw [Nat.add_mul,Nat.one_mul,Nat.add_right_comm w ((size hdr+1)^e) 1]
  omega

theorem computable_groupedRate {P : Type} [Primcodable P] {b n e : P → ℕ}
    (hb : Computable b) (hn : Computable n) (he : Computable e) :
    Computable (fun p => groupedRate (b p) (n p) (e p)) := by
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (KernelComputableAddress.primrec_pow Primrec.fst Primrec.snd).to₂.to_comp
  exact Primrec.nat_mul.to_comp.comp (.const 2) (Primrec.nat_add.to_comp.comp
    (pow.comp (Primrec.succ.to_comp.comp (computable_overhead hb hn)) he) (.const 2))

theorem grouped_rowMass_le (i : Input) (W : ℕ) (hW : 3 ≤ W) (hw : W ≤ i.b) (e : ℕ) :
    Interchange.Template.Data.rowMass e (groupedHeader i W) (groupedRows i W).count i.req.recordWidth ≤
      groupedRate i.b i.n e * localMass i.req e := by
  have pos : 0 < i.req.rows.count := (Nat.pow_pos (by decide : 0 < 2)).trans_le
    (Request.pow_digits_le i.req i.radix i.valid)
  have rows := (grouped_counts i W hW hw).1
  have hdr := grouped_header_growth i W hW hw
  apply row_bound i.req e _ (by omega) pos
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

/-- Handles the exact accounting width returned by the repair theorem. The
physical row count is the live grouped row count and the exponent in the
target is the same `e` as in the opcode bound. -/
theorem grouped_enlarged_mass_le (i : Input) (W : ℕ) (hW : 3 ≤ W) (hw : W ≤ i.b)
    (e : ℕ) (he : 1 ≤ e) :
    let hdr := groupedHeader i W
    mass (send hdr) (groupedRows i W).count (i.req.recordWidth+(size hdr+1)^e) ≤
      groupedRate i.b i.n e * localMass i.req e :=
  (enlarged_le_row e he _ _ _).trans (grouped_rowMass_le i W hW hw e)

/-- The emitted opcode coefficient can depend computably on the epoch. This
bound has exactly the form required by the native outer-body compiler. -/
theorem cubic_clock_le (i : Input) (W : ℕ) (hW : 3 ≤ W) (hw : W ≤ i.b)
    (e : ℕ) (he : 1 ≤ e) (K : ℕ) :
    let hdr := groupedHeader i W
    K * mass (send hdr) (groupedRows i W).count (i.req.recordWidth+(size hdr+1)^e) ≤
      (K*groupedRate i.b i.n e)*(localMass i.req e+1) := by
  refine (Nat.mul_le_mul_left K (grouped_enlarged_mass_le i W hW hw e he)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem computable_cubic_rate {P : Type} [Primcodable P] {K b n e : P → ℕ}
    (hK : Computable K) (hb : Computable b) (hn : Computable n) (he : Computable e) :
    Computable (fun p => K p * groupedRate (b p) (n p) (e p)) :=
  Primrec.nat_mul.to_comp.comp hK (computable_groupedRate hb hn he)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform local time and space in the physical bank volume -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROM
  InterchangeROMStageVolume Raw

theorem primrec_costFactor {X : Type} [Primcodable X] (k : Kind)
    {p l w s m half : X → ℕ} {t : X → Tape} (hp : Primrec p) (hl : Primrec l)
    (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (hh : Primrec half) (ht : Primrec t) :
    Primrec fun x => costFactor k (p x) (l x) (w x) (s x) (m x) (half x) (t x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (pr_input k (Primrec.nat_mul.comp hl hw) (Primrec.nat_mul.comp hl hs))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp hp)) (.const 2))) (.const 99))
    (primrec_factor k hp hl hw hs hm hh ht)

/-- The three allowances of the active ragged bank all scale linearly with
header size and total address/payload volume. -/
theorem charge_le (k : Kind) (p l w s m half : ℕ) (t : Tape) {A : Type} {P : A → Type}
    (rows : Series A) (pay : (a : A) → Series (P a)) (H : Tree) (width : ℕ)
    (hw : ∀ a, (pay a).count ≤ width) (xs : List Tree) (hx : domain rows pay p (inputs k l w s) xs) :
    let a := charge p (outputs k l w s) (inputs k l w s) (matrix k p l w s m half t) H rows.count width xs
    let cap := costFactor k p l w s m half t * InterchangeROMStageVolume.mass H rows.count width
    a.time ≤ cap ∧ a.cap ≤ cap ∧ a.depth ≤ cap := by
  obtain ⟨x,rfl⟩ := hx
  let data := rows.count*(width+1)+1
  have stream (z : Tree) (hz : z ∈ render rows pay x) :
      z.count+1 ≤ data*(2*(p+1)+2) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    apply stream_size rows pay width hw (fun a j => x a j i)
  have packet := packet_size (p:=p+1) rows width H (render rows pay x) stream
  rw [render_length] at packet
  let v := InterchangeROMStageVolume.mass H rows.count width
  have dh : H.count ≤ v := by dsimp [v,InterchangeROMStageVolume.mass]; omega
  have dd : data ≤ v := by dsimp [data,v,InterchangeROMStageVolume.mass]; omega
  have pos : 1 ≤ v := by dsimp [v,InterchangeROMStageVolume.mass]; omega
  have cost := Nat.mul_le_mul_left (factor k p l w s m half t) dd
  let time := 84*H.count + factor k p l w s m half t * data + 11
  have ht : time ≤ (95+factor k p l w s m half t)*v := by
    dsimp only [time]
    rw [Nat.add_mul]
    omega
  change time ≤ _ ∧ (InterchangeROM.packet H (render rows pay x)).count+time ≤ _ ∧ time ≤ _
  have hpeak : (InterchangeROM.packet H (render rows pay x)).count + time ≤ costFactor k p l w s m half t*v := by
    apply (Nat.add_le_add ((Nat.le_succ _).trans packet) ht).trans
    simp only [costFactor,v]
    ring_nf
    rfl
  have htime := (Nat.le_add_left time _).trans hpeak
  exact ⟨htime,hpeak,htime⟩

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.decode_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared time and peak bounds of the physical ground repair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROM

theorem inputs_domains {E W S : Type} (wide : W → List E) (short : S → List E) :
    LeafDomains (Inputs wide short) wide short :=
  ⟨.duplicate,.stage,.extract,.forward,.correct,.backward,.restore,.copyCube,.finish⟩

private theorem small_append {r : ℕ} {xs ys : List Tree} :
    small r (xs++ys) ↔ small r xs ∧ small r ys := by
  simp only [small,List.mem_append]
  grind

private theorem volume {r : ℕ} (xs : List Tree) (h : small r xs) (z : Tree) :
    (packet z xs).count ≤ z.count + 2 + xs.length*(r+1) := by
  have forest (as : List Tree) (hr : small r as) :
      (Task.forest id as).count ≤ 1 + as.length*(r+1) := by
    induction as with
    | nil => simp [Tree.count]
    | cons a as ih =>
      have h₁ := hr a (by simp)
      have h₂ := ih (fun v hv => hr v (by simp [hv]))
      simp only [Task.forest_cons,id_eq,Tree.count,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have := forest xs h
  simp only [packet,Tree.count]
  omega

variable {R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    {leaf : Leaf → List Tree → List Tree} {t : Spec R V U m} {half : R}
    {tag : X → Fin m → Bool} {fw bw : (X → R) → X → R}
    {advance : Bank R L X V → Bank R L X V}
    {wide : Bank R L X V → List Tree} {short : Bank R L X U → List Tree}

private theorem leaf_bounds (h : LeafSemantics leaf t half tag fw bw advance wide short)
    {n q r : ℕ} (hw : ∀ x, (wide x).length = n) (hs : ∀ y, (short y).length = q)
    (bw : ∀ x, small r (wide x)) (bs : ∀ x, small r (short x))
    {a xs} (src : Inputs wide short a xs) :
    xs.length ≤ 4*n+2*q ∧ (leaf a xs).length ≤ 4*n+2*q ∧ small r (leaf a xs) := by
  cases src <;> simp only [h.duplicate,h.stage,h.extract,h.forward,h.correct,h.backward,h.restore,
    h.copyCube,h.finish,List.length_append,hw,hs,small_append,bw,bs,and_true] <;> omega

theorem steps_length (n d : ℕ) : (steps n d).length = 4*d+8 := by
  simp [steps]
  omega

theorem steps_park {n d : ℕ} {s : Step} (h : s ∈ steps n d) : s.1 ≤ 3*n := by
  obtain ⟨k,a⟩ := s
  simp [steps,List.mem_replicate,Prod.mk.injEq] at h
  dsimp; omega

/-- Middle banks and saved prefixes are included once in the stack bound.
Only the local time factor is multiplied by the number of parked rows. -/
theorem allowance_steps (h : LeafSemantics leaf t half tag fw bw advance wide short)
    (n q r : ℕ) (hw : ∀ x, (wide x).length = n) (hs : ∀ x, (short x).length = q)
    (bw : ∀ x, small r (wide x)) (bs : ∀ x, small r (short x))
    (header : Tree) (d stage child loc cap depth : ℕ) (charge : Leaf → List Tree → Allowance)
    (cost : ∀ a xs, Inputs wide short a xs →
      (charge a xs).time ≤ loc + price stage q m (0,a)*child ∧
      (charge a xs).cap ≤ cap ∧ (charge a xs).depth ≤ depth)
    (x : Bank R L X V) :
    let v := header.count + 2 + (7*n+2*q)*(r+1)
    let overhead := 256*(v+1)
    let actual := allowance leaf charge header (steps n d) (wide x)
    actual.time ≤ 1+(4*d+8)*(loc+3*n*overhead+2)+(4*d*stage+4*q*m)*child ∧
    actual.cap ≤ cap+overhead ∧ actual.depth ≤ depth+overhead+1 := by
  intro v ov
  let tick := loc+3*n*ov+2
  have go (ss : List Step) (xs : List Tree)
      (limit : xs.length ≤ 7*n+2*q) (bounds : small r xs)
      (live : Ready leaf (Inputs wide short) ss xs) (park : ∀ s ∈ ss, s.1 ≤ 3*n) :
      let a := allowance leaf charge header ss xs
      a.time ≤ 1+ss.length*tick + (ss.map (price stage q m)).sum*child ∧
      a.cap ≤ cap+ov ∧ a.depth ≤ depth+ov+1 := by
    have hdr : (packet header xs).count ≤ v :=
      (volume xs bounds header).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _)
    induction ss generalizing xs with
    | nil => simp [allowance]; dsimp [ov]; omega
    | cons s ss ih =>
      obtain ⟨hlen,src,live'⟩ := live
      obtain ⟨_,lout,sout⟩ := leaf_bounds h hw hs bw bs src
      have lp := park s (by simp)
      let next := applyStep leaf xs s
      have ln : next.length ≤ 7*n+2*q := by
        simp only [next,applyStep,List.length_append,List.length_take_of_le hlen]; omega
      have sn : small r next :=
        small_append.mpr ⟨fun a ha => bounds a (List.mem_of_mem_take ha),sout⟩
      have hd : (packet header next).count ≤ v :=
        (volume _ sn _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ln) _)
      have ih' := ih next ln sn live' (fun a ha => park a (by simp [ha])) hd
      obtain ⟨ct,cc,cd⟩ := cost _ _ src
      have one : 256*(max (packet header xs).count (packet header next).count+1) ≤ ov :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le hdr hd) _)
      have step : (stageAllowance leaf charge header xs s).time + 2 ≤
          tick + price stage q m s*child := by
        have hp := Nat.mul_le_mul lp one
        dsimp only [stageAllowance]
        change _ + s.1*(256*(max (packet header xs).count (packet header next).count+1))+2 ≤ _
        change (charge s.2 (xs.drop s.1)).time ≤ loc + price stage q m s*child at ct
        dsimp only [tick]; omega
      have peak : (stageAllowance leaf charge header xs s).cap ≤ cap+ov :=
        Nat.add_le_add cc one
      have ret : (stageAllowance leaf charge header xs s).depth ≤ depth+ov :=
        Nat.add_le_add cd one
      rcases ih' with ⟨t',p',d'⟩
      change (stageAllowance ..).time + (allowance leaf charge header ss next).time + 2 ≤ _ ∧
        max (stageAllowance ..).cap (allowance leaf charge header ss next).cap ≤ _ ∧
        max ((stageAllowance ..).depth+1) (allowance leaf charge header ss next).depth ≤ _
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
      exact ⟨by omega,max_le peak p',max_le (by omega) d'⟩
  have v' := go (steps n d) (wide x) (by rw [hw]; omega) (bw x)
    (ready_steps h (inputs_domains wide short) n hw d x) (fun _ hs' => steps_park hs')
  simpa only [steps_length,total_price,tick] using v'

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalActual
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing an ordinary transition on a ragged physical bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM Space Raw

theorem costFactor_le_localFactor (k : Kind) (p l w s m half : ℕ) (t : Tape) :
    costFactor k p l w s m half t ≤ localFactor p l w s m half t := by
  dsimp only [localFactor]
  cases k <;> omega

theorem primrec_localFactor {X : Type} [Primcodable X]
    {p l w s m half : X → ℕ} {t : X → Tape} (hp : Primrec p) (hl : Primrec l)
    (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (hh : Primrec half) (ht : Primrec t) :
    Primrec fun x => localFactor (p x) (l x) (w x) (s x) (m x) (half x) (t x) :=
  let e k := primrec_costFactor k hp hl hw hs hm hh ht
  Primrec.nat_max.comp (e .duplicate) (Primrec.nat_max.comp (e .extract)
    (Primrec.nat_max.comp (e .restore) (Primrec.nat_max.comp (e .copyCube) (e .finish))))

theorem computable_localFactor {X : Type} [Primcodable X]
    {p l w s m half : X → ℕ} {t : X → Tape} (hp : Computable p) (hl : Computable l)
    (hw : Computable w) (hs : Computable s) (hm : Computable m) (hh : Computable half) (ht : Computable t) :
    Computable fun x => localFactor (p x) (l x) (w x) (s x) (m x) (half x) (t x) := by
  let Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Tape
  let f (q : Q) := localFactor q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
  have pr : Primrec f := primrec_localFactor (X:=Q)
    (p:=fun v => v.1) (l:=fun v => v.2.1) (w:=fun v => v.2.2.1) (s:=fun v => v.2.2.2.1)
    (m:=fun v => v.2.2.2.2.1) (half:=fun v => v.2.2.2.2.2.1) (t:=fun v => v.2.2.2.2.2.2)
    .fst (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))))
  let arg (x : X) : Q := (p x,l x,w x,s x,m x,half x,t x)
  have args : Computable arg := hp.pair (hl.pair (hw.pair (hs.pair (hm.pair (hh.pair ht)))))
  exact Computable.comp (f:=f) (g:=arg) pr.to_comp args

/-- Every ordinary transition emits the exact bank required by the Hermite
script and pays the same computed factor times the address/payload volume. -/
theorem local_transition {p l w s m half : ℕ} [Fact (p+1).Prime] (t : Tape)
    {A X : Type} {P : A → Type} (rows : Series A) (pay : (a : A) → Series (P a))
    (key : (a : A) → P a → X) (H : Tree) (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (hn : 0 < l*w) {tag : X → Fin m → Bool} {fw bw : (X → ZMod (p+1)) → X → ZMod (p+1)}
    {adv : Bank (ZMod (p+1)) (Fin l) X (Fin w) → Bank (ZMod (p+1)) (Fin l) X (Fin w)}
    (route : Leaf → Cmd) {a : Leaf} {xs ys : List Tree}
    (h : Transition (decode p w s m t) (half : ZMod (p+1)) tag fw bw adv
      (bank rows pay key) (bank rows pay key) a xs ys) (hLocal : ¬ Routed a)
    (env : Env) (r : Deck) (base : ℕ) (hd : DeckCap base r) :
    let cap := localFactor p l w s m half t * InterchangeROMStageVolume.mass H rows.count width
    BoundedFits env (choose (fun k => command k p l w s m half t) route a)
      (pile 0 (packet H xs) r) (pile 0 (packet H ys) r) cap (base+cap) cap := by
  let v := InterchangeROMStageVolume.mass H rows.count width
  have one (k : Kind) (x y : List Tree) (hx : domain rows pay p (inputs k l w s) x)
      (hy : eval rows pay k p l w s m half t x = y) :
      let cap := localFactor p l w s m half t * v
      BoundedFits env (command k p l w s m half t) (pile 0 (packet H x) r)
        (pile 0 (packet H y) r) cap (base+cap) cap := by
    subst y
    have step := bounded (half:=half) (m:=m) rows pay k t hn H width hw x hx env r base hd
    obtain ⟨time,space,depth⟩ := charge_le k p l w s m half t rows pay H width hw x hx
    have increase := Nat.mul_le_mul_right v (costFactor_le_localFactor k p l w s m half t)
    exact step.mono (time.trans increase) (Nat.add_le_add_left (space.trans increase) base) (depth.trans increase)
  cases h with
  | duplicate x => exact one .duplicate _ _ ⟨_,rfl⟩ (duplicate rows pay key t x)
  | stage x => exact (hLocal trivial).elim
  | extract x y =>
    apply one .extract _ _ _ (extract rows pay key t x y)
    simp only [bank,←render_cat]
    exact ⟨_,rfl⟩
  | forward x y => exact (hLocal trivial).elim
  | correct x y => exact (hLocal trivial).elim
  | backward x y => exact (hLocal trivial).elim
  | restore x y z =>
    apply one .restore _ _ _ (restore rows pay key t x y z)
    simp only [bank,←render_cat]
    exact ⟨_,rfl⟩
  | copyCube x y z =>
    apply one .copyCube _ _ _ (copyCube rows pay key t x y z)
    simp only [bank,←render_cat]
    exact ⟨_,rfl⟩
  | finish x y z c =>
    apply one .finish _ _ _ (finish rows pay key t x y z c)
    simp only [bank,←render_cat]
    exact ⟨_,rfl⟩

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded release of the selected repair program on a packed bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip CommonRegisters Space InterchangeROM

variable {R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    {t : Spec R V U m} {half : R} {tag : X → Fin m → Bool} {fw bw : (X → R) → X → R}
    {advance : Bank R L X V → Bank R L X V} {wide : Bank R L X V → List Tree}
    {short : Bank R L X U → List Tree}

open InterchangeROMRepair.Physical.LocalTable.Lift
open InterchangeROMTable

/-- The encoded length of each lane stays linear in the number of records
times the payload width, including the zero-width field case. -/
theorem bank_small {A X : Type} {P : A → Type} {p l n : ℕ} (rows : Series A)
    (pay : (a : A) → Series (P a)) (key : (a : A) → P a → X) (width : ℕ)
    (hw : ∀ a, (pay a).count ≤ width) (x : Bank (ZMod (p+1)) (Fin l) X (Fin n)) :
    small (1+rows.count*(2+width*(2*p+2))) (bank rows pay key x) := by
  have stripe_size {T : Type} (s : Series T) (data : T → Tree) (k : ℕ)
      (h : ∀ u, (data u).count ≤ k) : (stripe s data).count ≤ 1+s.count*(k+1) := by
    have aux (l : List T) : (Task.forest data l).count ≤ 1+l.length*(k+1) := by
      induction l with
      | nil => simp [Tree.count]
      | cons a l ih =>
        simp only [Task.forest_cons,Tree.count,List.length_cons,Nat.add_mul,Nat.one_mul]
        have := h a
        omega
    simpa only [stripe,Series.tab,Task.forest_map,id_eq,Series.count] using aux s.explore
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  have payload_size (a : A) :
      (stripe (pay a) fun j => numeral (coords key x a j i).val).count ≤ 1+width*(2*p+2) := by
    have digit (j : P a) : (numeral (coords key x a j i).val).count ≤ 2*p+1 := by
      change size (tally _) ≤ _
      rw [size_tally,tally,List.length_replicate]
      have h := ZMod.val_lt (coords key x a j i)
      omega
    have h := stripe_size (pay a) _ _ digit
    apply h.trans
    simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_right (2*p+2) (hw a)) 1
  have h := stripe_size rows _ _ payload_size
  simpa only [show (1+width*(2*p+2))+1=2+width*(2*p+2) by omega] using h

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Peak space and child-call charges of the complete selected repair program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeROM InterchangeAddress
  NearSquareRoot.Interchange.Template InterchangeROMStageVolume Interchange.StageScript InterchangeSpectralFibre

theorem computable_releaseRate {T : Type} [Primcodable T] {p n q s L : T → ℕ}
    (hp : Computable p) (hn : Computable n) (hq : Computable q) (hs : Computable s) (hL : Computable L) :
    Computable fun x => releaseRate (p x) (n x) (q x) (s x) (L x) := by
  let add := Primrec.nat_add.to_comp
  let mul := Primrec.nat_mul.to_comp
  have o : Computable fun x => overheadRate (p x) (n x) (q x) :=
    mul.comp (.const 256) (add.comp (.const 4)
      (mul.comp (add.comp (mul.comp (.const 7) hn) (mul.comp (.const 2) hq))
        (add.comp (mul.comp (.const 2) hp) (.const 6))))
  exact add.comp (add.comp (add.comp (.const 3) hL) o)
    (mul.comp (add.comp (mul.comp (.const 4) hs) (.const 8))
      (add.comp (add.comp hL (mul.comp (mul.comp (.const 3) hn) o)) (.const 2)))

theorem resource_bounds (h : Tree) (N width p n q s L : ℕ) :
    let M := InterchangeROMStageVolume.mass h N width
    let r := 1+N*(2+width*(2*p+2))
    let ov := 256*(h.count+2+(7*n+2*q)*(r+1)+1)
    let C := releaseRate p n q s L
    1+(4*s+8)*(L*M+3*n*ov+2) ≤ C*M ∧ L*M+ov+1 ≤ C*M := by
  dsimp only
  let M := InterchangeROMStageVolume.mass h N width
  let o := overheadRate p n q
  have hpos : 1 ≤ M := by dsimp [M,InterchangeROMStageVolume.mass]; omega
  have hsmall : (1+N*(2+width*(2*p+2)))+1 ≤ (2*p+6)*M := by
    dsimp [M,InterchangeROMStageVolume.mass]; ring_nf; omega
  have hhdr : h.count+3 ≤ 4*M := by dsimp [M,InterchangeROMStageVolume.mass]; omega
  have hov : 256*(h.count+2+(7*n+2*q)*(1+N*(2+width*(2*p+2))+1)+1) ≤ o*M := by
    calc
      _ ≤ 256*(4*M+(7*n+2*q)*((2*p+6)*M)) := by
        apply Nat.mul_le_mul_left
        have e := Nat.mul_le_mul_left (7*n+2*q) hsmall
        omega
      _ = _ := by dsimp [o,overheadRate] <;> ring
  have inner : L*M+3*n*(256*(h.count+2+(7*n+2*q)*(1+N*(2+width*(2*p+2))+1)+1))+2 ≤
      (L+3*n*o+2)*M := by
    calc
      _ ≤ L*M+3*n*(o*M)+2*M := Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left (3*n) hov) (L*M)) (by omega)
      _ = _ := by ring
  constructor
  · calc
      _ ≤ M+(4*s+8)*((L+3*n*o+2)*M) :=
        Nat.add_le_add hpos (Nat.mul_le_mul_left _ inner)
      _ ≤ (3*M+L*M+o*M)+(4*s+8)*((L+3*n*o+2)*M) := by
        apply Nat.add_le_add_right
        omega
      _ = (3+L+o+(4*s+8)*(L+3*n*o+2))*M := by ring
  · calc
      _ ≤ L*M+o*M+M := Nat.add_le_add (Nat.add_le_add_left hov _) hpos
      _ ≤ (3*M+L*M+o*M)+(4*s+8)*((L+3*n*o+2)*M) := by
        omega
      _ = (3+L+o+(4*s+8)*(L+3*n*o+2))*M := by ring

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

theorem computable_compiledRate {L : Data → ℕ} (h : Computable L) :
    Computable fun x => compiledRate x (L x) :=
  computable_releaseRate Data.primrec_modulusIndex.to_comp
    (Primrec.nat_mul.to_comp.comp (Data.primrec_header 4).to_comp
      ((Raw.primrec_rowCount.comp (Data.primrec_header 2)).to_comp))
    (Primrec.nat_mul.to_comp.comp (Data.primrec_header 4).to_comp
      ((Raw.primrec_checkCount.comp (Data.primrec_header 2)).to_comp))
    ((Sizes.primrec_pencilOrder.comp (Data.primrec_header 2)).to_comp) h

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.bank_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parent-independent release with request-specific clocks and space -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom InterchangeROM
  InterchangeSpace Space

variable {Q : Type} (leaf : Leaf → List Tree → List Tree) (emit : Leaf → List Tree → List Q)
    (localCost : Leaf → List Tree → Allowance) (h : Tree)

private theorem peak_append (f : Q → ℕ) (a b : List Q) :
    childPeak f (a++b) = max (childPeak f a) (childPeak f b) := by
  apply le_antisymm
  · apply childPeak_le
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (le_childPeak f hq).trans (le_max_left ..)
    · exact (le_childPeak f hq).trans (le_max_right ..)
  · apply max_le
    · exact childPeak_le _ _ _ fun _ hq => le_childPeak _ (List.mem_append_left _ hq)
    · exact childPeak_le _ _ _ fun _ hq => le_childPeak _ (List.mem_append_right _ hq)

/-- Adding request-specific clocks to each leaf adds exactly their sum to
the schedule's clock. The tape and return peaks each reserve one child. -/
theorem allowance_split (ss : List Step) (xs : List Tree) (time data depth : Q → ℕ) :
    let full a u := withChildren (localCost a u) (emit a u) time data depth
    let stand := allowance leaf localCost h ss xs
    let run := allowance leaf full h ss xs
    let qs := docket leaf emit ss xs
    run.time = stand.time + (qs.map time).sum ∧
      run.cap ≤ stand.cap + childPeak data qs ∧ run.depth ≤ stand.depth + childPeak depth qs := by
  induction ss generalizing xs with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons s ss ih =>
    let full a u := withChildren (localCost a u) (emit a u) time data depth
    let head := emit s.2 (xs.drop s.1)
    let rest := docket leaf emit ss (applyStep leaf xs s)
    let A := stageAllowance leaf localCost h xs s
    let B := allowance leaf localCost h ss (applyStep leaf xs s)
    let A' := stageAllowance leaf full h xs s
    let B' := allowance leaf full h ss (applyStep leaf xs s)
    have atime : A'.time = A.time + (head.map time).sum := by
      dsimp [A',A,full,stageAllowance,withChildren,head]; omega
    have acap : A'.cap = A.cap + childPeak data head := by
      dsimp [A',A,full,stageAllowance,withChildren,head]; omega
    have adepth : A'.depth = A.depth + childPeak depth head := by
      dsimp [A',A,full,stageAllowance,withChildren,head]; omega
    obtain ⟨bt,bc,bd⟩ := ih (applyStep leaf xs s)
    change B'.time = B.time + (rest.map time).sum at bt
    change B'.cap ≤ B.cap + childPeak data rest at bc
    change B'.depth ≤ B.depth + childPeak depth rest at bd
    change A'.time+B'.time+2 = A.time+B.time+2+((head++rest).map time).sum ∧
      max A'.cap B'.cap ≤ max A.cap B.cap+childPeak data (head++rest) ∧
      max (A'.depth+1) B'.depth ≤ max (A.depth+1) B.depth+childPeak depth (head++rest)
    rw [List.map_append,List.sum_append,peak_append,peak_append,atime,bt,acap,adepth]
    exact ⟨by omega,by omega,by omega⟩

private theorem ready_in_docket (dom : Leaf → List Tree → Prop) (ss : List Step) (xs : List Tree)
    (ok : Ready leaf dom ss xs) {all : List Q} (inc : ∀ q ∈ docket leaf emit ss xs, q ∈ all) :
    Ready leaf (fun a u => dom a u ∧ ∀ q ∈ emit a u, q ∈ all) ss xs := by
  induction ss generalizing xs with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨ok.1,⟨ok.2.1,fun q hq => inc q (List.mem_append_left _ hq)⟩,
      ih _ ok.2.2 fun q hq => inc q (List.mem_append_right _ hq)⟩

/-- No child solver outside the emitted list is required. The generated
command and its ledger do not depend on the recursive parent or its prices. -/
theorem command_open (job : Job Q) (prog : Leaf → Cmd) (dom : Leaf → List Tree → Prop)
    (stepsOpen : ∀ a u, dom a u →
      let z := localCost a u
      InterchangeROMSequence.Step job (prog a) h (Task.forest id u) (packet h (leaf a u)) (emit a u)
        z.time z.cap z.depth)
    (ss : List Step) (xs : List Tree) (ok : Ready leaf dom ss xs) :
    let a := allowance leaf localCost h ss xs
    InterchangeROMSequence.Step job (command prog ss) h (Task.forest id xs) (packet h (runSteps leaf ss xs))
      (docket leaf emit ss xs) a.time a.cap a.depth := by
  intro a parent env time data depth child r base hr
  let full k u := withChildren (localCost k u) (emit k u) time data depth
  let dom' k u := dom k u ∧ ∀ q ∈ emit k u, q ∈ docket leaf emit ss xs
  have realizes : Realizes leaf dom' full prog h (parent::env) := by
    intro k u good d b hd
    have run := stepsOpen k u good.1 parent env time data depth
      (fun q hq => child q (good.2 q hq)) d b hd
    exact run.mono le_rfl (by apply le_of_eq; exact Nat.add_assoc ..) le_rfl
  have admitted : Ready leaf dom' ss xs := ready_in_docket leaf emit dom ss xs ok fun _ hx => hx
  have run := command_bounded realizes ss xs admitted r base hr
  obtain ⟨ht,hc,hd⟩ := allowance_split leaf emit localCost h ss xs time data depth
  apply run.mono ht.le _ hd
  exact (Nat.add_le_add_left hc base).trans (Nat.add_assoc ..).symm.le

/-- The single small-child list used by the interchange recursion. -/
theorem at_of_open {job : Job Q} {c : Cmd} {h u v : Tree} {qs : List Q} {t s d K : ℕ}
    (run : InterchangeROMSequence.Step job c h u v qs t s d) (ht : t ≤ K) (hs : s ≤ K) (hd : d ≤ K)
    (parent : Cmd) : InterchangeROMRecursion.At parent c job qs [] (.fork h u) v K 0 0 := by
  intro env time data depth solve r base hr
  have a := run parent env time data depth (fun y hy => solve y (List.mem_append_left _ hy)) r base hr
  simp only [List.append_nil] at *
  apply a.mono (Nat.add_le_add_right ht _) _ _
  · exact (Nat.add_le_add_right (Nat.add_le_add_left hs base) _).trans <|
      (Nat.add_assoc ..).le.trans (Nat.add_le_add_left (le_max_left ..) base)
  · exact (Nat.add_le_add_right hd _).trans (le_max_left ..)

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalOpenModel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A deterministic bank model carrying the exact native request list -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  InterchangeROM InterchangeROMSequence

variable {R V U L X : Type} [Field R] [Fintype V] [Fintype U] {m : ℕ}
    {t : Spec R V U m} {half : R} {tag : X → Fin m → Bool}
    {fw bw : (X → R) → X → R} {advance : Bank R L X V → Bank R L X V}
    {wide : Bank R L X V → List Tree} {short : Bank R L X U → List Tree}

private theorem append_eq_of_size {E : Type} {a b c d : List E} (h : a.length=c.length) :
    a++b=c++d ↔ a=c ∧ b=d :=
  ⟨fun e => List.append_inj e h,fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩

/-- Fixed bank arities make the saved inputs recoverable from their concatenation. -/
theorem transition_right_unique {n q : ℕ} (hw : ∀ x, (wide x).length=n)
    (hs : ∀ x, (short x).length=q) (iw : Function.Injective wide) (is : Function.Injective short)
    {a : Leaf} {u v w : List Tree}
    (s : Transition t half tag fw bw advance wide short a u v)
    (s' : Transition t half tag fw bw advance wide short a u w) : v=w := by
  have unique {a : Leaf} {u v u' v' : List Tree}
      (l : Transition t half tag fw bw advance wide short a u v)
      (r : Transition t half tag fw bw advance wide short a u' v') (e : u=u') : v=v' := by
    cases l <;> cases r <;>
      simp only [append_eq_of_size,List.length_append,hw,hs,iw.eq_iff,is.eq_iff] at e <;> grind only
  exact unique s s' rfl

private theorem exists_transition {a : Leaf} {u : List Tree} (h : Inputs wide short a u) :
    ∃ v, Transition t half tag fw bw advance wide short a u v := by
  cases h with
  | duplicate x => exact ⟨_,.duplicate x⟩
  | stage x => exact ⟨_,.stage x⟩
  | extract x y => exact ⟨_,.extract x y⟩
  | forward x y => exact ⟨_,.forward x y⟩
  | correct x y => exact ⟨_,.correct x y⟩
  | backward x y => exact ⟨_,.backward x y⟩
  | restore x y z => exact ⟨_,.restore x y z⟩
  | copyCube x y z => exact ⟨_,.copyCube x y z⟩
  | finish x y z w => exact ⟨_,.finish x y z w⟩

/-- Choose the requests from one open run of a typed transition. The
choices are used only in its proof; native code is already fixed. -/
theorem model_of_steps {Q : Type} (job : Job Q) (prog : Leaf → Cmd) (header : Tree)
    (charge : Leaf → List Tree → Allowance) (ok : Leaf → List Tree → List Q → Prop)
    {n q : ℕ} (hw : ∀ x, (wide x).length=n) (hs : ∀ x, (short x).length=q)
    (iw : Function.Injective wide) (is : Function.Injective short)
    (run : ∀ a u v, Transition t half tag fw bw advance wide short a u v →
      ∃ qs, ok a u qs ∧ InterchangeROMSequence.Step job (prog a) header (Task.forest id u) (packet header v) qs
        (charge a u).time (charge a u).cap (charge a u).depth) :
    ∃ (model : Leaf → List Tree → List Tree) (docket : Leaf → List Tree → List Q),
      LeafSemantics model t half tag fw bw advance wide short ∧
        ∀ a u, Inputs wide short a u → ok a u (docket a u) ∧
          InterchangeROMSequence.Step job (prog a) header (Task.forest id u) (packet header (model a u))
            (docket a u) (charge a u).time (charge a u).cap (charge a u).depth := by
  classical
  let tr := Transition t half tag fw bw advance wide short
  let model (a : Leaf) (u : List Tree) := if h : ∃ v, tr a u v then h.choose else []
  have eqn (a u v) (hv : tr a u v) : model a u = v := by
    have hx : ∃ w, tr a u w := ⟨v,hv⟩
    simpa only [model,dite_eq_left hx] using transition_right_unique hw hs iw is hx.choose_spec hv
  have pick (a u) (h : Inputs wide short a u) : ∃ qs, ok a u qs ∧
      InterchangeROMSequence.Step job (prog a) header (Task.forest id u) (packet header (model a u))
        qs (charge a u).time (charge a u).cap (charge a u).depth := by
    obtain ⟨v,hv⟩ := exists_transition (t:=t) (half:=half) (tag:=tag) (fw:=fw) (bw:=bw) (advance:=advance) h
    rw [eqn _ _ _ hv]
    exact run a u v hv
  let docket (a : Leaf) (u : List Tree) := if h : Inputs wide short a u then (pick a u h).choose else []
  refine ⟨model,docket,⟨fun x => eqn _ _ _ (.duplicate x),fun x => eqn _ _ _ (.stage x),
    fun x y => eqn _ _ _ (.extract x y),fun x y => eqn _ _ _ (.forward x y),
    fun x y => eqn _ _ _ (.correct x y),fun x y => eqn _ _ _ (.backward x y),
    fun x y z => eqn _ _ _ (.restore x y z),fun x y z => eqn _ _ _ (.copyCube x y z),
    fun x y z w => eqn _ _ _ (.finish x y z w)⟩,?_⟩
  intro a u hu
  simpa only [docket,dite_eq_left hu] using (pick a u hu).choose_spec

end InterchangeROMRepair.Physical

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedCaseRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native repair release from four typed physical passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeROM InterchangeAddress Interchange.Template
  InterchangeROMStageVolume Interchange.StageScript InterchangeSpectralFibre

theorem computable_ordinaryFactor : Computable ordinaryFactor :=
  LocalTable.Lift.computable_localFactor Data.primrec_modulusIndex.to_comp
    (Data.primrec_header 4).to_comp (Raw.primrec_rowCount.comp (Data.primrec_header 2)).to_comp
    (Raw.primrec_checkCount.comp (Data.primrec_header 2)).to_comp (Data.primrec_header 2).to_comp
    (Raw.primrec_halfCode.comp Data.primrec_modulusIndex).to_comp Data.primrec_repair.to_comp

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected interchange with an exact ledger for a nonuniform recursive parent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  IntegerMultiplication.Strip.Dims Space InterchangeSpace InterchangeROM InterchangeROMAddress
  Interchange.Template Interchange.StageScript InterchangeSpectralFibre

private theorem docket_bounded {Q : Type} (leaf : Leaf → List Tree → List Tree)
    (emit : Leaf → List Tree → List Q) (dom : Leaf → List Tree → Prop)
    (num : Leaf → ℕ) (valid : Q → Prop)
    (one : ∀ k u, dom k u → (emit k u).length ≤ num k ∧ ∀ q ∈ emit k u, valid q)
    (ss : List Step) (xs : List Tree) (ok : Ready leaf dom ss xs) :
    (docket leaf emit ss xs).length ≤ (ss.map fun s => num s.2).sum ∧
      ∀ q ∈ docket leaf emit ss xs, valid q := by
  induction ss generalizing xs with
  | nil => simp [docket]
  | cons s ss ih =>
    obtain ⟨a,b⟩ := one s.2 (xs.drop s.1) ok.2.1
    obtain ⟨c,d⟩ := ih (applyStep leaf xs s) ok.2.2
    exact ⟨by simpa only [docket,List.length_append,List.map_cons,List.sum_cons] using Nat.add_le_add a c,
      fun q hq => (List.mem_append.mp hq).elim (b q) (d q)⟩

theorem packed_injective {A D : Type} {l w p : ℕ} (addr : Series A) (pay : Series D) :
    Function.Injective (fun u : Bank (ZMod (p+1)) (Fin l) (A × D) (Fin w) =>
      LocalTable.Lift.bank addr (fun _ => pay) Prod.mk u) := by
  intro u v eq
  have e := LocalTable.Lift.render_injective addr (fun _ => pay) eq
  funext a z i
  rcases z with ⟨z,j⟩
  have h := congrFun (congrFun (congrFun e z) j) (finProdFinEquiv (a,i))
  let F : Fin l × Fin w ≃ Fin (l*w) := finProdFinEquiv
  change u (F.symm (F (a,i))).1 (z,j) (F.symm (F (a,i))).2 =
    v (F.symm (F (a,i))).1 (z,j) (F.symm (F (a,i))).2 at h
  simpa only [Equiv.symm_apply_apply] using h

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D Q : Type}
variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

/-- The same compiled command accepts every parent. The only child runs it uses
are exactly those in the emitted finite list, with their individual clocks. -/
theorem program_open_of_phases (h : Data.Valid j threshold x) (pay : Series D) (width : ℕ)
    (hw : pay.count ≤ width) (job : Job Q) (valid : Q → Prop) (L : ℕ)
    (phases : ∀ k u v, transfer h P G S f pay k u v →
      let H := send (header f P G S)
      let z := L*InterchangeROMStageVolume.mass H (SweepBank.layout P G S x.a x.m x.b f).count width
      ∃ qs : List Q, qs.length ≤ phaseCalls h k ∧ (∀ q∈qs, valid q) ∧
        InterchangeROMSequence.Step job (commands x k) H (Task.forest id u) (packet H v) qs z z z)
    (u : x.Wide P G S f D) :
    let H := send (header f P G S)
    let M := InterchangeROMStageVolume.mass H (SweepBank.layout P G S x.a x.m x.b f).count width
    ∃ qs : List Q, qs.length ≤ x.calls ∧ (∀ q ∈ qs, valid q) ∧ ∀ parent,
      InterchangeROMRecursion.At parent (program x) job qs [] (packet H (wideBank x P G S f pay u))
        (packet H (wideBank x P G S f pay (swapPayload u))) (compiledRate x L*M) 0 0 := by
  intro H M
  let ord := SweepBank.layout P G S x.a x.m x.b f
  let n := x.labels*rows x
  let q := x.labels*checks x
  let s := Sizes.pencilOrder x.m
  let shape := 1+ord.count*(2+width*(2*x.modulusIndex+2))
  let w := wideBank x P G S f pay
  let b := shortBank x P G S f pay
  let charge (_ : Leaf) (_ : List Tree) : Allowance := ⟨L*M,L*M,L*M⟩
  let good (a : Leaf) (_ : List Tree) (qs : List Q) := qs.length ≤ phaseCalls h a ∧ ∀ y ∈ qs, valid y
  have hw' (y) : (w y).length = n := LocalTable.Lift.bank_length ..
  have hs' (y) : (b y).length = q := LocalTable.Lift.bank_length ..
  have per (a v z) (tr : transfer h P G S f pay a v z) :
      ∃ qs, good a v qs ∧ InterchangeROMSequence.Step job (commands x a) H (Task.forest id v)
        (packet H z) qs (charge a v).time (charge a v).cap (charge a v).depth := by
    obtain ⟨qs,hl,hv,hs⟩ := phases a v z tr
    exact ⟨qs,⟨hl,hv⟩,hs⟩
  obtain ⟨model,emit,sem,run⟩ := model_of_steps job (commands x) H charge good hw' hs'
    (packed_injective ord pay) (packed_injective ord pay) per
  let ss := steps n s
  have ready := ready_steps sem (inputs_domains ..) n hw' s u
  obtain ⟨hl,hv⟩ := docket_bounded model emit (Inputs w b) (phaseCalls h) valid
    (fun a v hv => (run a v hv).1) ss (w u) ready
  let stage := Raw.rowCount x.m * cost (Data.wordPrice h) (Data.predictorStage h)
  have total : (ss.map fun a => phaseCalls h a.2).sum ≤ x.calls := by
    change ((steps n s).map (price stage q x.m)).sum ≤ x.calls
    rw [total_price]
    simpa only [s,stage,q,checks,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Data.predictor_charge h
  refine ⟨_,hl.trans total,hv,?_⟩
  have openrun := command_open model emit charge H job (commands x) (Inputs w b)
    (fun a u hu => (run a u hu).2) ss (w u) ready
  let ac := allowance model charge H ss (w u)
  have eb := allowance_steps sem n q shape hw' hs'
    (bank_small ord (fun _ => pay) Prod.mk width (fun _ => hw))
    (bank_small ord (fun _ => pay) Prod.mk width (fun _ => hw))
    H s 0 0 (L*M) (L*M) (L*M) charge
    (fun _ _ _ => ⟨by simp [charge], le_rfl, le_rfl⟩) u
  let o := 256*(H.count+2+(7*n+2*q)*(shape+1)+1)
  obtain ⟨ht,hc,hd⟩ := eb
  change ac.time ≤ 1+(4*s+8)*(L*M+3*n*o+2)+(4*s*0+4*q*x.m)*0 at ht
  simp only [Nat.mul_zero,Nat.add_zero] at ht
  change ac.cap ≤ L*M+o at hc
  change ac.depth ≤ L*M+o+1 at hd
  obtain ⟨tlim,slim⟩ := resource_bounds H ord.count width x.modulusIndex n q s L
  have cap : L*M+o+1 ≤ compiledRate x L*M := slim
  have entire := at_of_open openrun (ht.trans tlim) (hc.trans ((Nat.le_succ _).trans cap)) (hd.trans cap)
  have er : runSteps model ss (w u) = w (swapPayload u) :=
    (run_steps sem n hw' s u).trans (congrArg w (Data.schedule_payload h u))
  rw [er] at entire
  exact entire

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedOpenLocal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BatchFrame.gather_padded _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Discharging ordinary phases of the open recursive selected command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  IntegerMultiplication.Strip.Dims Space InterchangeSpace InterchangeROM InterchangeROMAddress
  Interchange.Template

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D Q : Type}
variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

set_option maxHeartbeats 800000 in
private theorem empty_local_step (h : Data.Valid j threshold x) (pay : Series D) (width : ℕ)
    (hw : pay.count ≤ width) (job : Job Q) {k u v} (tr : transfer h P G S f pay k u v)
    (localPhase : ¬ LocalTable.Lift.Routed k) :
    let H := send (header f P G S)
    let M := InterchangeROMStageVolume.mass H (SweepBank.layout P G S x.a x.m x.b f).count width
    let cost := ordinaryFactor x*M
    InterchangeROMSequence.Step job (commands x k) H (Task.forest id u) (packet H v) [] cost cost cost := by
  intro H M cost parent env time data depth _ deck base hd
  have hl : 0 < x.labels := h.1.2.2.2.2.2.2.1
  have hrow : 0 < Raw.rowCount x.m := by
    unfold Raw.rowCount Sizes.rows Sizes.basisCount Sizes.pencilOrder
    positivity
  have actual := LocalTable.Lift.local_transition x.repair (SweepBank.layout P G S x.a x.m x.b f)
    (fun _ => pay) Prod.mk H width (fun _ => hw) (Nat.mul_pos hl hrow) (commands x) tr localPhase
    (parent::env) deck base hd
  change BoundedFits (parent::env) (LocalTable.Lift.choose (matrixLeaf x) (commands x) k)
    (pile 0 (packet H u) deck) (pile 0 (packet H v) deck) cost (base+cost) cost at actual
  have eq : LocalTable.Lift.choose (matrixLeaf x) (commands x) k = commands x k := by cases k <;> rfl
  rw [eq] at actual
  simp only [List.map_nil,List.sum_nil,Nat.add_zero,childPeak,List.foldr_nil]
  exact actual

/-- Local expansion of any open physical stage, with the same finite list. -/
theorem extend_open {Q : Type} {job : Job Q} {c : Cmd} {h u v : Tree} {qs : List Q} {t s d b : ℕ}
    (run : InterchangeROMSequence.Step job c h u v qs t s d) (ht : t ≤ b) (hs : s ≤ b) (hd : d ≤ b) :
    InterchangeROMSequence.Step job c h u v qs b b b := by
  intro parent env price data depth solve deck base cap
  exact (run parent env price data depth solve deck base cap).mono (Nat.add_le_add_right ht _)
    (Nat.add_le_add_right (Nat.add_le_add_left hs base) _) (Nat.add_le_add_right hd _)

/-- Five arithmetic phases compile without calling the parent. Each of the
remaining four phases supplies its real list of parent invocations. -/
theorem program_open_of_routed (h : Data.Valid j threshold x) (pay : Series D) (width : ℕ)
    (hw : pay.count ≤ width) (job : Job Q) (valid : Q → Prop) (L : ℕ)
    (routed : ∀ k u v, LocalTable.Lift.Routed k → transfer h P G S f pay k u v →
      let H := send (header f P G S)
      let z := L*InterchangeROMStageVolume.mass H (SweepBank.layout P G S x.a x.m x.b f).count width
      ∃ qs : List Q, qs.length ≤ phaseCalls h k ∧ (∀ q∈qs, valid q) ∧
        InterchangeROMSequence.Step job (commands x k) H (Task.forest id u) (packet H v) qs z z z)
    (u : x.Wide P G S f D) :
    let H := send (header f P G S)
    let M := InterchangeROMStageVolume.mass H (SweepBank.layout P G S x.a x.m x.b f).count width
    ∃ qs : List Q, qs.length ≤ x.calls ∧ (∀ q ∈ qs, valid q) ∧ ∀ parent,
      InterchangeROMRecursion.At parent (program x) job qs [] (packet H (wideBank x P G S f pay u))
        (packet H (wideBank x P G S f pay (swapPayload u))) (compiledRate x (max L (ordinaryFactor x))*M) 0 0 := by
  apply program_open_of_phases h pay width hw job valid (max L (ordinaryFactor x)) _ u
  intro k v z tr
  let M := InterchangeROMStageVolume.mass (send (header f P G S)) (SweepBank.layout P G S x.a x.m x.b f).count width
  by_cases hr : LocalTable.Lift.Routed k
  · obtain ⟨qs,hlen,hval,run⟩ := routed k v z hr tr
    have le := Nat.mul_le_mul_right M (le_max_left L (ordinaryFactor x))
    exact ⟨qs,hlen,hval,extend_open run le le le⟩
  · have le := Nat.mul_le_mul_right M (le_max_right L (ordinaryFactor x))
    exact ⟨[],Nat.zero_le _,by simp,extend_open (empty_local_step h pay width hw job tr hr) le le le⟩

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectPacked
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The child domain of the selected address program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeAddress InterchangeROMTable

/-- At the recursive ABI the payload order is the declared finite stripe. Every
request emitted on a valid native geometry is therefore packed at that exact
width over the original finite ground-field alphabet. -/
theorem packed_of_opcode_valid {x : Data} [NeZero x.b] {j threshold : ℕ}
    (h : Valid j threshold x) {f N width : ℕ} (hf : 0<f) {P G S : Tape}
    (ok : ∀ k∈P++G++S, 2≤k ∧ k≤x.b) {q : Request x.b}
    (valid : OpcodeProgram.Valid f N width P G S (x.recordGood (Series.natural width)) q) :
    q.Packed (fun a : x.Ground => numeral a.val) ∧ q.width=f ∧ q.recordWidth=width ∧ q.rows.count=N := by
  rcases valid with ⟨⟨qw,qn,qr⟩,data,shape⟩
  refine ⟨⟨Request.admissible_inherited (radix_gt_one h) ok shape,by omega,?_⟩,qw,qr,qn⟩
  intro k
  rw [qr]
  exact data k

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled native interchange, with its physical recursive requests -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeSpace InterchangeROM InterchangeROMAddress
  Interchange.Template InterchangeAddress

/-- The command is the single effective template compiler `Selected.program`.
Its local cost has one absolute header exponent and a computable template factor.
Each actual recursive invocation retains its original payload and width. -/
theorem program_native : ∃ e : ℕ, 1 ≤ e ∧ ∃ K : Data → ℕ, Computable K ∧
    ∀ {j threshold f width : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
      (_ : Data.Valid j threshold x) {P G S : Tape} (_ : ∀ k∈P++G++S, 2≤k ∧ k≤x.b)
      {D : Type} (pay : Series D) (_ : pay.count ≤ width) (u : x.Wide P G S f D),
      let hdr := header f P G S
      let H := send hdr
      let N := (x.stageRows P G S f).count
      let M := InterchangeROMStageVolume.mass H N (width+(size hdr+1)^e)
      ∃ qs : List (Request x.b), qs.length ≤ x.calls ∧
        (∀ y ∈ qs, OpcodeProgram.Valid f N width P G S (x.recordGood pay) y) ∧ ∀ parent,
        InterchangeROMRecursion.At parent (program x) (Request.job x.b) qs []
          (packet H (wideBank x P G S f pay u)) (packet H (wideBank x P G S f pay (swapPayload u)))
          (K x*M) 0 0 := by
  obtain ⟨e,he,L,hL,route⟩ := routed_open_q684
  refine ⟨e,he,fun x => compiledRate x (max (L x) (ordinaryFactor x)),
    computable_compiledRate (Primrec.nat_max.to_comp.comp hL computable_ordinaryFactor),?_⟩
  intro j threshold f width x nz prime h P G S ok D pay hw u
  let big := width+(size (header f P G S)+1)^e
  have hbig : pay.count ≤ big := hw.trans (Nat.le_add_right width _)
  exact program_open_of_routed h pay big hbig (Request.job x.b)
    (OpcodeProgram.Valid f (x.stageRows P G S f).count width P G S (x.recordGood pay)) (L x)
    (route h ok pay hw) u

/-- At the center-machine ABI, every element of the open ledger is a packed,
admissible smaller interchange with the same ground alphabet and record width. -/
theorem program_packed : ∃ e : ℕ, 1 ≤ e ∧ ∃ K : Data → ℕ, Computable K ∧
    ∀ {j threshold f width : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
      (_ : Data.Valid j threshold x) {P G S : Tape} (_ : ∀ k∈P++G++S, 2≤k ∧ k≤x.b)
      (_ : 0 < f) (u : x.Wide P G S f (Fin width)),
      let pay := Series.natural width
      let hdr := header f P G S
      let H := send hdr
      let N := (x.stageRows P G S f).count
      let M := InterchangeROMStageVolume.mass H N (width+(size hdr+1)^e)
      ∃ qs : List (Request x.b), qs.length ≤ x.calls ∧
        (∀ y ∈ qs, y.Packed (fun a : x.Ground => InterchangeROMTable.numeral a.val) ∧
          y.width=f ∧ y.recordWidth=width ∧ y.rows.count=N) ∧ ∀ parent,
        InterchangeROMRecursion.At parent (program x) (Request.job x.b) qs []
          (packet H (wideBank x P G S f pay u)) (packet H (wideBank x P G S f pay (swapPayload u)))
          (K x*M) 0 0 := by
  obtain ⟨e,he,K,hK,run⟩ := program_native
  refine ⟨e,he,K,hK,?_⟩
  intro j threshold f width x nz prime h P G S ok hf u
  obtain ⟨qs,count,typed,actual⟩ := run h ok (Series.natural width) (Series.count_natural width).le u
  exact ⟨qs,count,fun y hy => Data.packed_of_opcode_valid h hf ok (typed y hy),actual⟩

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The packed cubic phase on the actual grouped parent rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  NearSquareRoot.Interchange NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeSpectralFibre
  NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical NearSquareRoot.InterchangeROMFamily

/-- The selected cubic program supplies the middle component on every legal
template. Its whole emitted recursive ledger lies in the smaller bank. The
header exponent is absolute and its coefficient is computed from the template. -/
theorem selected_main : ∃ e : ℕ, ∃ K : Template.Data → ℕ, Computable K ∧
    ∀ {j t : ℕ} (x : Template.Data) (h : Template.Data.Valid j t x) (q : Request x.b)
      (ok : Packed (@value (x.modulusIndex+1)) q) (hw : positions x.a x.m < q.width),
      let i := InterchangeROMStars.frame x.a x.m q h.1.2.2.1.two_le
        (by have := h.1.2.2.2.2.2.1; omega) hw ok.1
      let W := x.labels*Raw.rowCount x.m
      let op : key i W → key i W := swapMain (OuterReserves.main x.a x.m)
      ∀ v : tensor i x.modulusIndex x.labels (Raw.rowCount x.m),
        ∃ sm : List (Request x.b), sm.length ≤ x.calls ∧
          (∀ y∈sm, Packed (@value (x.modulusIndex+1)) y ∧ y.width=f i ∧ y.recordWidth=q.recordWidth ∧
            y.rows.count=(groupedRows i W).count) ∧
          ∀ parent, At parent (Selected.program x) (job x.b) sm [] (cubic i v) (cubic i (permute v op))
            (K x*(localMass q e+1)) 0 0 := by
  obtain ⟨e,he,K,comp,run⟩ := Selected.program_packed
  let rate (x : Template.Data) := K x*groupedRate x.b (x.a+x.m+x.a) e
  have a : Computable (fun x : Template.Data => x.a) := (Template.Data.primrec_header 3).to_comp
  have m : Computable (fun x : Template.Data => x.m) := (Template.Data.primrec_header 2).to_comp
  refine ⟨e,rate,computable_cubic_rate comp (Template.Data.primrec_header 1).to_comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp a m) a) (.const e),?_⟩
  intro j t x h q ok hw i W op v
  have hb := h.1.2.2.1.two_le
  let : NeZero x.b := ⟨by omega⟩
  let : Fact (x.modulusIndex+1).Prime := ⟨modulus h ▸ h.1.1⟩
  have wide := legal_width h
  have less : W < x.b := (bank_width x).trans_lt h.1.2.2.2.2.1
  have dims := packed_dimensions hb W (by have := wide.1; dsimp only [W]; omega) less q i.n ok.1
  obtain ⟨sm,len,safe,exec⟩ := run h dims (lanes_pos i.slots i.inside) v
  exact ⟨sm,len,safe,fun parent => (exec parent).mono (cubic_clock_le i W wide.1 wide.2 e he (K x)) le_rfl le_rfl⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterComponents
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concrete native component certificates for the selected family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFamily

/-- All three operands are specified commands computed from the numeric
template. The two physical bank passes have one joint degree; the Hermite
program retains its own absolute compiler degree and literal child ledger. -/
theorem native_components_q684_oai (F : InterchangeROMFront.Core) :
    ∃ kb kc ku : ℕ, ComponentRuns F templateEnter templateLeave kb kc ku := by
  obtain ⟨kb,B,_,wires⟩ := template_wires
  obtain ⟨kc,C,_,middle⟩ := selected_main
  refine ⟨kb,kc,kb,?_⟩
  intro j t x h
  refine ⟨B x,C x,B x,?_⟩
  intro parent q good hw
  obtain ⟨enter,leave⟩ := wires x h q good hw parent
  refine ⟨enter,?_,leave⟩
  intro u
  obtain ⟨ledger,length,children,run⟩ := middle x h q good hw u
  exact ⟨ledger,length,children,run parent⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components_q684_oai
