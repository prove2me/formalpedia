-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.spectral_admissible_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T04:46:38.076588+00:00
-- url     : https://prove2.me/submissions/fc44ff34-f7ea-4eb4-afac-482377e1d265

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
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
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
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
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxFin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic and padded coordinates of a valid coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable (box : List (ℕ × ℕ))

variable {box} {k l : ℕ}

/-- In `ZMod a ⊕ Fin b`, the left summand enumerates the valid axis coordinates and
the right summand enumerates the padding, giving exactly one slot per binary address. -/
theorem card_padded (hb : BoxShape.Valid k l box) [∀ i, NeZero (modulus box i)] :
    Fintype.card ((i : Fin box.length) → ZMod (modulus box i) ⊕ Fin (padding box i)) = 2 ^ k := by
  classical
  have h (i : Fin box.length) : modulus box i + padding box i = 2 ^ (box.get i).1 := by
    exact Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2
  rw [Fintype.card_pi]
  simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin, h]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTIsomorphism
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scaled residues of mixed-radix addresses

Axis zero varies fastest. The scaled Chinese remainder isomorphism is additive, and its
coordinate of a mixed-radix rank is the original digit translated by a function of
strictly earlier digits. Composite, pairwise coprime radices are allowed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

open Finset
variable {d : ℕ}

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

theorem scaled_apply (x : ZMod (∏ i, a i)) (i : Fin d) :
    scaled a h x i = weight a i * ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ x := by
  change weight a i * (ZMod.prodEquivPi a h x i) = _
  rw [ZMod.prodEquivPi_apply]

@[simp] theorem scaled_natCast (r : ℕ) (i : Fin d) :
    scaled a h (r : ZMod (∏ j, a j)) i = weight a i * (r : ZMod (a i)) := by
  rw [scaled_apply, map_natCast]

/-- Adding a more significant digit contributes a multiple of every earlier axis length. -/
theorem dvd_prefix {i j : Fin d} (hij : i < j) : a i ∣ «prefix» a j :=
  dvd_prod_of_mem _ (mem_Iio.mpr hij)

/-- Triangular formula `yᵢ = tᵢ + μᵢ ∑_{j < i} Pⱼ tⱼ` on every address. -/
theorem scaled_rank (t : Fin d → ℕ) (i : Fin d) :
    scaled a h (rank a t : ZMod (∏ j, a j)) i =
      (t i : ZMod (a i)) + weight a i * ((∑ j ∈ Iio i, «prefix» a j * t j : ℕ) : ZMod (a i)) := by
  rw [scaled_natCast]
  unfold rank
  push_cast
  have hrestrict : (∑ j, («prefix» a j : ZMod (a i)) * (t j : ZMod (a i))) =
      ∑ j ∈ insert i (Iio i), («prefix» a j : ZMod (a i)) * (t j : ZMod (a i)) := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [(ZMod.natCast_eq_zero_iff ..).mpr (dvd_prefix a hij), zero_mul]
  rw [hrestrict, sum_insert (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top), mul_add, ← mul_assoc, weight_mul_prefix a h, one_mul]

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTBalanced
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembly of the padded CRT routing tree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT
open CRTTree

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type} [∀ i, NeZero (a i)]

theorem paddedPermutation_valid (h : Pairwise (fun i j => (a i).Coprime (a j)))
    (t : ∀ i, ZMod (a i)) : paddedPermutation a E (fun i => Sum.inl (t i)) =
      fun i => Sum.inl (scaled a h (rank a (fun j => (t j).val)) i) := by
  let p := build (a := a) (E := E) (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)
  funext i
  have h' := p.property (fun j => Sum.inl (t j)) t (fun _ _ => rfl) i (by simp)
  have fi : ((List.finRange d).toFinset.filter (· < i)) = Finset.Iio i := by ext; simp
  rw [scaled_rank a h]
  simpa only [p, paddedPermutation, partialRank, fi, ZMod.natCast_zmod_val] using h'

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

/-- Coordinatewise relative errors carry no dimension-dependent factor in ℓ². -/
theorem euclidean_norm_le_mul_of_coordinates (z x : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u * ‖x i‖) :
    ‖z‖ ≤ u * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit array sizes for fixed-point convolution

With the parameters of the integer multiplication algorithm the packed array
has bit volume between `n` and `48*n`. These estimates include the partial
last digit, all invalid box addresses, and padding to a power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

/-- Any permutation or zero-padding of unsigned radix digits is an admissible
input to the forward transform's Euclidean norm estimate. -/
theorem digit_array_norm {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = capacity n)
    (z : EuclideanSpace ℂ ι) (hz : ∀ i, ‖z i‖ ≤ (2 : ℝ) ^ width n) :
    ‖z‖ ≤ (2 : ℝ) ^ (4*addressBits n) := by
  have hw := width_le_twice_addressBits hn
  have hcap : (Fintype.card ι : ℝ) = (2 : ℝ)^addressBits n := by
    rw [hcard, capacity, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * (2 : ℝ)^width n :=
      NearSquareRoot.euclidean_norm_le_of_coordinates _ (by positivity) hz
    _ ≤ (2 : ℝ)^addressBits n * 2^width n := by
      rw [hcap]
      gcongr
      exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num)))
    _ = (2 : ℝ)^(addressBits n + width n) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width and accuracy of complex record multiplication

A complex record uses P192's signed pair of fixed-width words. Its multiplication
forms four full signed integer products, adds and subtracts them in pairs,
shifts both components towards zero, and re-encodes at the original width.
The integer headroom below covers products of two represented operands of norm
up to `2^(13k)`, including before the fractional bits are discarded.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem product_norm_le {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ ≤ (2 : ℝ) ^ (26 * k) := by
  rw [norm_mul, show 26 * k = 13 * k + 13 * k by omega, pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

/-- Linear width suffices before returning the product to the stored grid. -/
theorem product_fits {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ * (2 : ℝ) ^ fractionBits k + 2 < (2 : ℝ) ^ componentBits k := by
  calc
    _ ≤ (2 : ℝ) ^ (26 * k) * 2 ^ fractionBits k + 2 := by
      gcongr; exact product_norm_le hx hy
    _ = (2 : ℝ) ^ (96 * k) * 2 + 2 := by
      rw [← pow_add, show 26 * k + fractionBits k = 96 * k + 1 by
        unfold fractionBits; omega, pow_succ]
    _ < (2 : ℝ) ^ componentBits k := by
      rw [componentBits, pow_add]
      norm_num
      linarith [show 1 ≤ (2 : ℝ) ^ (96 * k) from one_le_pow₀ (by norm_num)]

/-- Includes truncation of both signed components. -/
theorem multiply_error {k : ℕ} (x y : Record k)
    (hx : ‖value k x‖ ≤ (2 : ℝ) ^ (13 * k))
    (hy : ‖value k y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖value k (multiply k x y) - value k x * value k y‖ ≤ 1 / (2 : ℝ) ^ (70 * k) := by
  refine (Grid.confident (fractionBits k) x y (product_fits hx hy)).trans ?_
  rw [fractionBits, pow_succ]
  exact le_of_eq (by field_simp)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact digit records and the phase-stream seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem scaled_digit_lt {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    n * 2 ^ fractionBits k < 2 ^ componentBits k := by
  calc
    _ ≤ 2 ^ (13 * k) * 2 ^ fractionBits k := Nat.mul_le_mul_right _ h
    _ < _ := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold fractionBits componentBits
      omega

theorem value_digit {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    value k (digitRecord k n) = (n : ℂ) := by
  let a : Grid.Cell := ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩
  have ha : Grid.focus (componentBits k) a := by
    change |((n * 2 ^ fractionBits k : ℕ) : ℤ)| < (2 : ℤ) ^ _ ∧ |(0 : ℤ)| < 2 ^ _
    rw [Int.abs_natCast, abs_zero]
    exact ⟨by exact_mod_cast scaled_digit_lt h, by positivity⟩
  change Grid.toC (Grid.aspect (Grid.wrapMap _ a)) / _ = _
  rw [Grid.recovers _ ha]
  simp [a, Grid.toC]

@[simp]
theorem value_seed (k : ℕ) : value k (digitRecord k 1) = 1 := by
  simpa using value_digit (k := k) (n := 1) (Nat.one_le_pow _ _ (by decide))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Precision
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point convolution and exact recovery

We use the Euclidean norm on an entire array, including its padded coordinates.
The scale `q` in the manuscript is `2^k`. The individual complex products and
the final rescaling may each introduce an error of up to `q ^ (-70 : ℤ)`
per coordinate. Both forward transforms and the adjoint are rounded as well.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

theorem norm_pointwiseProduct_le (x y : EuclideanSpace ℂ ι) :
    ‖pointwiseProduct x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply euclidean_norm_le_mul_of_coordinates _ y (norm_nonneg x)
  intro i
  change ‖x i * y i‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)

theorem pointwiseProduct_error (x y x' y' : EuclideanSpace ℂ ι) :
    ‖pointwiseProduct x' y' - pointwiseProduct x y‖ ≤
      ‖x' - x‖ * ‖y'‖ + ‖x‖ * ‖y' - y‖ := by
  have eqn : pointwiseProduct x' y' - pointwiseProduct x y =
      pointwiseProduct (x' - x) y' + pointwiseProduct x (y' - y) := by
    ext i
    change x' i * y' i - x i * y i = (x' i - x i) * y' i + x i * (y' i - y i)
    ring
  rw [eqn]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_pointwiseProduct_le ..) (norm_pointwiseProduct_le ..))

private theorem addDyadic {q x y : ℝ} (hq : 2 ≤ q) {e : ℤ}
    (hx : x ≤ q ^ e) (hy : y ≤ q ^ e) : x + y ≤ q ^ (e + 1) := by
  have hq' : 0 < q := by linarith
  rw [zpow_add₀ hq'.ne', zpow_one]
  calc
    _ ≤ q ^ e + q ^ e := add_le_add hx hy
    _ = q ^ e * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (zpow_nonneg hq'.le _)

private theorem mulDyadic {q x y : ℝ} (hq : 0 < q) {a b : ℤ} (hy : 0 ≤ y)
    (hx : x ≤ q ^ a) (hy' : y ≤ q ^ b) : x * y ≤ q ^ (a + b) := by
  rw [zpow_add₀ hq.ne']
  exact mul_le_mul hx hy' hy (zpow_nonneg hq.le _)

private theorem dyadicMono {q : ℝ} (hq : 2 ≤ q) {a b : ℤ} (h : a ≤ b) :
    q ^ a ≤ q ^ b := zpow_le_zpow_right₀ (by linarith) h

/-- Entrywise grid errors on all padded records, measured in the Euclidean norm. -/
private theorem arrayRoundoff {q : ℝ} (hq : 2 ≤ q) (hdim : (Fintype.card ι : ℝ) ≤ q)
    (x y : EuclideanSpace ℂ ι) (h : ∀ i, ‖x i - y i‖ ≤ q ^ (-70 : ℤ)) :
    ‖x - y‖ ≤ q ^ (-69 : ℤ) := by
  have hq' : 0 < q := by linarith
  have hs : Real.sqrt (Fintype.card ι) ≤ q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hq'.le, hdim.trans (by nlinarith)⟩
  have he := euclidean_norm_le_of_coordinates (x - y) (zpow_nonneg hq'.le (-70)) h
  apply he.trans
  apply mulDyadic (a := 1) (b := -70) hq' (zpow_nonneg hq'.le _)
  · simpa using hs
  · rfl

/-- Bounds on the stored pointwise product, including rounding each complex
record after multiplication. The second bound admits this array as an input
to the rounded adjoint. -/
theorem roundedProductBounds {q : ℝ} (hq : 2 ≤ q) (hdim : (Fintype.card ι : ℝ) ≤ q)
    {x y x' y' p : EuclideanSpace ℂ ι}
    (hx : ‖x‖ ≤ q ^ (4 : ℤ)) (hy : ‖y‖ ≤ q ^ (4 : ℤ))
    (hex : ‖x' - x‖ ≤ q ^ (-40 : ℤ)) (hey : ‖y' - y‖ ≤ q ^ (-40 : ℤ))
    (hp : ∀ i, ‖p i - x' i * y' i‖ ≤ q ^ (-70 : ℤ)) :
    ‖p - pointwiseProduct x y‖ ≤ q ^ (-30 : ℤ) ∧ ‖p‖ ≤ q ^ (12 : ℤ) := by
  have hq' : 0 < q := by linarith
  have hy' : ‖y'‖ ≤ q ^ (5 : ℤ) := by
    calc
      ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa using norm_add_le (y' - y) y
      _ ≤ _ := addDyadic hq (hey.trans (dyadicMono hq (by decide : (-40 : ℤ) ≤ 4))) hy
  have hxy := mulDyadic hq' (norm_nonneg _) hex hy'
  have hyx := mulDyadic hq' (norm_nonneg _) hx hey
  have habs : ‖pointwiseProduct x' y' - pointwiseProduct x y‖ ≤ q ^ (-34 : ℤ) :=
    (pointwiseProduct_error ..).trans (addDyadic hq hxy
      (hyx.trans (dyadicMono hq (by decide : (4 : ℤ) + -40 ≤ -40 + 5))))
  have hr := arrayRoundoff hq hdim p (pointwiseProduct x' y') hp
  have herr : ‖p - pointwiseProduct x y‖ ≤ q ^ (-30 : ℤ) := by
    calc
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub p (pointwiseProduct x' y') _
      _ ≤ q ^ (-33 : ℤ) := addDyadic hq (hr.trans (dyadicMono hq (by decide))) habs
      _ ≤ _ := dyadicMono hq (by decide)
  have hprod : ‖pointwiseProduct x y‖ ≤ q ^ (8 : ℤ) :=
    (norm_pointwiseProduct_le ..).trans (mulDyadic hq' (norm_nonneg _) hx hy)
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ‖p - pointwiseProduct x y‖ + ‖pointwiseProduct x y‖ := by
      simpa using norm_add_le (p - pointwiseProduct x y) (pointwiseProduct x y)
    _ ≤ q ^ (9 : ℤ) := addDyadic hq (herr.trans (dyadicMono hq (by decide))) hprod
    _ ≤ _ := dyadicMono hq (by decide)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero padding for the synchronized product of cyclic-axis transforms.
The occupied coordinates on axis `i` are the left summand of `A i ⊕ B i`.
On its complement each local transform is the identity, as in the
exact-restoration construction in the integer multiplication algorithm. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Finset Matrix

variable {ι R : Type*} {A : ι → Type*} (B : ι → Type*)

theorem occupied_injective : Function.Injective (occupied (A := A) B) :=
  fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)

@[simp] theorem zeroExtend_occupied [Zero R] (f : (∀ i, A i) → R) (x : ∀ i, A i) :
    zeroExtend B f (occupied B x) = f x :=
  (occupied_injective B).extend_apply ..

theorem zeroExtend_off [Zero R] (f : (∀ i, A i) → R) {y : ∀ i, A i ⊕ B i}
    (hy : y ∉ Set.range (occupied B)) : zeroExtend B f y = 0 :=
  Function.extend_apply' _ _ _ hy

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery on the padded product of cyclic axes

Instantiate the fixed-point error analysis with the exact padded residue-box transform.
On valid addresses, nearest-integer recovery then returns the integer cyclic convolution.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open SynchronizedPadding Matrix WithLp
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) [∀ i, NeZero (a i)]

/-- The input norm bound follows from the maximum input digit and the size
of the physical (padded) array. -/
theorem paddedDigit_norm {S : ℕ} [NeZero S] {n : ℕ} (hn : 2 ≤ n)
    (e : ZMod S ≃+ Box a) (f : Fin S → ℕ) (hf : ∀ i, f i < 2^DigitPacking.width n)
    (hcard : Fintype.card (PaddedBox a b) = DigitPacking.capacity n) :
    ‖paddedArray a b (cyclicDigit f ∘ e.symm)‖ ≤ (2 : ℝ)^(4*DigitPacking.addressBits n) := by
  apply DigitPacking.digit_array_norm hn hcard
  intro x
  by_cases hx : x ∈ Set.range (occupied (A := fun i => ZMod (a i)) (fun i => Fin (b i)))
  · obtain ⟨y, rfl⟩ := hx
    simp [paddedArray, cyclicDigit, zeroExtend_occupied]
    exact_mod_cast (hf _).le
  · simp [paddedArray, zeroExtend_off _ _ hx]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic tape addresses for the padded residue tensor

Axis zero varies fastest. Encoding a valid coordinate places its residue before
the padded tail. The inverse extracts the coordinate's contiguous bit field by a
division and a reduction modulo the axis's power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem field_inl (i : Fin box.length) (x : ZMod (modulus box i)) :
    (field hb i (.inl x)).val = ((ZMod.finEquiv _).symm x).val := rfl

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddressOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Occupied tape addresses are traversed in mixed-radix order

Widen each axis digit from its actual cyclic range to its padded dyadic range.
This preserves the ordering of the mixed-radix rank. Thus a streaming filter
testing axis validity visits the digits in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

theorem widenRank_strictMono {d : ℕ} (a b : Fin d → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ b i) : StrictMono (widenRank d a b) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro x y hxy
    have ih' := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    simp only [widenRank]
    have hdiv := Nat.div_le_div_right (c := a 0) hxy.le
    rcases hdiv.eq_or_lt with he | he
    · rw [he]
      exact Nat.add_lt_add_right (by
        have hx := Nat.mod_add_div x (a 0)
        have hy := Nat.mod_add_div y (a 0)
        rw [he] at hx; omega) _
    · have hm := Nat.mod_lt x (ha 0)
      have ht := Nat.mul_le_mul_left (b 0) (ih' he : _ + 1 ≤ _)
      rw [Nat.mul_succ] at ht
      have h₀ := hb 0
      omega

private theorem rank_head {d : ℕ} {a : Fin (d+1) → ℕ} (x : (i : Fin (d+1)) → Fin (a i)) :
    (finPiFinEquiv x).val = (x 0).val + a 0 * (finPiFinEquiv (fun i => x i.succ)).val := by
  simp only [finPiFinEquiv_apply]
  rw [Fin.sum_univ_succ]
  apply congrArg₂ Nat.add
  · change (x 0).val * (∏ j : Fin 0, a (Fin.castLE (by omega) j)) = _
    simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i.succ).val * (∏ j : Fin (i.val+1), a (Fin.castLE i.succ.isLt.le j)) = _
  rw [Fin.prod_univ_succ]
  change (x i.succ).val * (a 0 * _) = a 0 * ((x i.succ).val * _)
  rw [Nat.mul_left_comm]
  congr 1

theorem widenRank_val {d : ℕ} (a b : Fin d → ℕ) (hb : ∀ i, a i ≤ b i)
    (x : (i : Fin d) → Fin (a i)) :
    widenRank d a b (finPiFinEquiv x).val =
      (finPiFinEquiv (fun i => Fin.castLE (hb i) (x i))).val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [widenRank, rank_head]
    have h₀ := (x 0).isLt
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀,
      Nat.add_mul_div_left _ _ (by omega : 0 < a 0), Nat.div_eq_of_lt h₀, Nat.zero_add]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hb i.succ) (fun i => x i.succ)]
    rfl


variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem digitSlot_val (t : Fin (∏ i, modulus box i)) : (digitSlot hb t).val =
    widenRank box.length (modulus box) (fun i => 2^(box.get i).1) t.val := by
  let u := finPiFinEquiv.symm t
  have H (i : Fin box.length) : modulus box i ≤ 2^(box.get i).1 :=
    (hb.axisBounds _ (List.get_mem _ i)).2.2.2
  have he (i : Fin box.length) :
      field hb i (Sum.inl (ZMod.finEquiv _ (u i))) = Fin.castLE (H i) (u i) := by
    apply Fin.ext
    rw [field_inl hb i, RingEquiv.symm_apply_apply]; rfl
  have valEq := widenRank_val (modulus box) _ H u
  change (finPiFinEquiv (fun i => field hb i (Sum.inl (ZMod.finEquiv _ (u i))))).val = _
  simp_rw [he]
  simpa only [u, Equiv.apply_symm_apply] using valEq.symm

theorem digitSlot_strictMono : StrictMono (digitSlot hb) := by
  intro i j hij
  rw [Fin.lt_def, digitSlot_val, digitSlot_val]
  exact widenRank_strictMono _ _ (fun t => NeZero.pos (modulus box t))
    (fun t => (hb.axisBounds _ (List.get_mem _ t)).2.2.2) hij

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedCRTStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing dense streams into the padded Fourier array and back

The CRT permutation here is the balanced recursive construction. Conjugating by
the physical tape address equivalence relates the mask and record scans to the
tensor's residue coordinates on both the occupied and unoccupied slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedPadding ResidueFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)] [NeZero (∏ i, modulus box i)]

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv _ i).val = i.val := by
  cases n <;> first | exact Fin.elim0 i | rfl

private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective
  rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem crtSlotPerm_digitSlot (t : Fin (∏ i, modulus box i)) :
    crtSlotPerm hb (digitSlot hb t) = residueSlot hb t := by
  let u := finPiFinEquiv.symm t
  change recordIndex hb (CRT.paddedPermutation _ _ ((recordIndex hb).symm ((recordIndex hb)
    (fun i => Sum.inl (ZMod.finEquiv _ (u i)))))) = _
  rw [Equiv.symm_apply_apply, CRT.paddedPermutation_valid (pairwise hb)]
  have castRank : (CRT.rank (modulus box) (fun i => (ZMod.finEquiv _ (u i)).val) : ZMod _) =
      ZMod.finEquiv (∏ i, modulus box i) t := by
    simp only [finEquiv_val]
    rw [CRT.rank_eq_finPiFinEquiv, finEquiv_cast t]
    simp [u]
  rw [castRank]
  rfl

/-- An arbitrary compact payload array becomes the exact zero-extended tensor after
the scan and the forward CRT permutation. -/
theorem scatter_after_crt {A : Type} [Zero A] (f : Fin (∏ i, modulus box i) → A) :
    scatter hb 0 f ∘ (crtSlotPerm hb).symm =
      zeroExtend (fun i => Fin (padding box i))
        (f ∘ (ZMod.finEquiv _).symm ∘ (CRT.scaled _ (pairwise hb)).symm) ∘
          (recordIndex hb).symm := by
  let E := CRT.scaled _ (pairwise hb)
  funext j
  dsimp only [Function.comp_apply]
  by_cases hj : j ∈ Set.range (residueSlot hb)
  · obtain ⟨t,rfl⟩ := hj
    have h₁ : (crtSlotPerm hb).symm (residueSlot hb t) = digitSlot hb t := by
      rw [← crtSlotPerm_digitSlot, Equiv.symm_apply_apply]
    rw [h₁, scatter, (digitSlot_strictMono hb).injective.extend_apply]
    simp [residueSlot, zeroExtend_occupied]
  · have h₁ : (crtSlotPerm hb).symm j ∉ Set.range (digitSlot hb) := by
      rintro ⟨t, ht⟩
      exact hj ⟨t, (crtSlotPerm_digitSlot hb t).symm.trans ((Equiv.eq_symm_apply _).mp ht)⟩
    have h₂ : (recordIndex hb).symm j ∉ Set.range
        (occupied (A := fun i => ZMod (modulus box i)) (fun i => Fin (padding box i))) := by
      rintro ⟨z,hz⟩
      apply hj
      use (ZMod.finEquiv _).symm (E.symm z)
      simpa only [residueSlot, RingEquiv.apply_symm_apply, E, AddEquiv.apply_symm_apply] using
        ((Equiv.eq_symm_apply _).mp hz)
    rw [scatter, Function.extend_apply' _ _ _ h₁, zeroExtend_off _ _ h₂]

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

theorem unpackDigits_lt (b m : ℕ) (x : Word) (i : Fin m) :
    unpackDigits b m x i < 2^b := by
  simpa [unpackDigits, (Lea.crop_ b m x.reverse).1 i] using value_lt (Lea.crop b m x.reverse i)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering digit convolution in fixed-width records

The two coordinatewise multiplies below are P192's signed encoded complex
multiplication with its actual truncating shifts. The resulting norm bound supplies the quarter-unit margin used by the
add-half-then-shift routine in `PrecisionRecovery`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable {ι : Type*} [Fintype ι]

private theorem subarray_bound {q : ℝ} (hq : 2 ≤ q) (x y : EuclideanSpace ℂ ι)
    {a b : ℤ} (h : a ≤ b) (herr : ‖x - y‖ ≤ q ^ a) (hn : ‖y‖ ≤ q ^ b) :
    ‖x‖ ≤ q ^ (b+1) := by
  have hq' : 0 < q := by linarith
  have h₂ := (zpow_le_zpow_right₀ (by linarith : 1 ≤ q) h)
  calc
    _ ≤ ‖x-y‖ + ‖y‖ := norm_le_norm_sub_add _ _
    _ ≤ q^b + q^b := add_le_add (herr.trans h₂) hn
    _ ≤ _ := by rw [zpow_add₀ hq'.ne', zpow_one]; nlinarith [zpow_pos hq' b]

private theorem powerScale (k t : ℕ) :
    ((2 : ℝ)^k) ^ (t : ℤ) = (2 : ℝ)^(t*k) := by rw [zpow_natCast, ← pow_mul, Nat.mul_comm]

private theorem inverseScale (k t : ℕ) :
    ((2 : ℝ)^k) ^ (-(t : ℤ)) = 1 / (2 : ℝ)^(t*k) := by
  rw [zpow_neg, powerScale, one_div]

/-- Simultaneous local rounding and headroom of the actual pointwise product. -/
private theorem productArray_estimates {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (x y : ι → Record k)
    (ha : ‖a‖ ≤ (2 : ℝ)^(4*k)) (hb : ‖b‖ ≤ (2 : ℝ)^(4*k))
    (hx : ‖recordArray x - U a‖ ≤ 1 / (2 : ℝ)^(40*k))
    (hy : ‖recordArray y - U b‖ ≤ 1 / (2 : ℝ)^(40*k)) :
    (∀ j, ‖recordArray (productArray x y) j - recordArray x j * recordArray y j‖ ≤ 1 / (2:ℝ)^(70*k)) ∧
      ‖recordArray (productArray x y)‖ ≤ (2:ℝ)^(12*k) := by
  let q := (2 : ℝ)^k
  let p := recordArray (productArray x y)
  have hq : 2 ≤ q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hm : (Fintype.card ι : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hcard
  have pos (t : ℕ) : q^(t : ℤ) = (2 : ℝ)^(t*k) := powerScale k t
  have neg (t : ℕ) : q^(-(t : ℤ)) = 1 / (2 : ℝ)^(t*k) := inverseScale k t
  have e4 : q^(4 : ℤ) = (2 : ℝ)^(4*k) := pos 4
  have e12 : q^(12 : ℤ) = (2 : ℝ)^(12*k) := pos 12
  have e13 : q^(13 : ℤ) = (2 : ℝ)^(13*k) := pos 13
  have e40 : q^(-40 : ℤ) = 1 / (2 : ℝ)^(40*k) := neg 40
  have e70 : q^(-70 : ℤ) = 1 / (2 : ℝ)^(70*k) := neg 70
  have input (u : EuclideanSpace ℂ ι) (v : ι → Record k)
      (hu : ‖u‖ ≤ q^(4 : ℤ)) (hv : ‖recordArray v - U u‖ ≤ q^(-40 : ℤ))
      (j : ι) : ‖value k (v j)‖ ≤ (2 : ℝ)^(13*k) := by
    rw [← e13]
    exact (PiLp.norm_apply_le (recordArray v) j).trans <|
      (subarray_bound hq _ _ (by decide) hv (by simpa using hu)).trans
        (zpow_le_zpow_right₀ (by linarith) (by decide : (4 : ℤ) + 1 ≤ 13))
  rw [← e4] at ha hb
  rw [← e40] at hx hy
  have hp (j : ι) : ‖p j - (recordArray x) j * (recordArray y) j‖ ≤ q^(-70 : ℤ) := by
    rw [e70]
    exact multiply_error _ _ (input a x ha hx j) (input b y hb hy j)
  exact ⟨fun j => (hp j).trans_eq e70, (roundedProductBounds hq hm (by simpa using ha)
    (by simpa using hb) hx hy hp).2.trans_eq e12⟩

/-- The physical inverse transform receives an array inside its certified input range. -/
theorem productArray_input_bound {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (x y : ι → Record k)
    (ha : ‖a‖ ≤ (2 : ℝ)^(4*k)) (hb : ‖b‖ ≤ (2 : ℝ)^(4*k))
    (hx : ‖recordArray x - U a‖ ≤ 1 / (2 : ℝ)^(40*k))
    (hy : ‖recordArray y - U b‖ ≤ 1 / (2 : ℝ)^(40*k)) :
    ‖recordArray (productArray x y)‖ ≤ (2:ℝ)^(12*k) :=
  (productArray_estimates hk hcard U a b x y ha hb hx hy).2

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication FixedPoint
noncomputable section
variable {ι : Type} [Fintype ι]

namespace Layers

variable {k : ℕ}

/-- The accumulated error of all completed layers. -/
theorem Approximates.error {p : Layers ι k} {U : Space ι →ₗᵢ[ℂ] Space ι}
    (h : p.Approximates U) (hk : 1 ≤ k) (r : ι → Record k)
    (hr : ‖recordArray r‖ ≤ (2 : ℝ)^(12*k)) :
    ‖recordArray (p.run r p.count) - U (recordArray r)‖ ≤ 1 / (2 : ℝ)^(40*k) := by
  let v j := recordArray (p.run r j)
  have he := (transformLayerPrecision p.ideal v hk h.depth hr
    (fun j hj => h.localError j hj _) (le_refl p.count)).1
  simpa only [v, run, h.factorization] using he

end Layers

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductRecovery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From input digits through rounded transform layers to output bits

The input and output of each numerical instruction are arrays of finite P192 records.
For a given forward and adjoint layer program, the per-layer Euclidean error bound
implies correctness of the whole multiplication calculation on each accepted box.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication ResidueFourier SynchronizedPadding FixedPoint DigitPacking

noncomputable section
variable {d : ℕ} (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
variable (cop : Pairwise fun i j => (a i).Coprime (a j))

theorem decode_inputRecords {n : ℕ} (hn : 2 ≤ n) (x : Bits.Word) :
    recordArray (inputRecords a b cop n x) = residueOperand a b cop n x := by
  ext i
  change value (addressBits n) (digitRecord _ _) =
    zeroExtend (fun j => Fin (b j)) _ i
  by_cases hi : i ∈ Set.range (occupied (A := fun j => ZMod (a j)) (fun j => Fin (b j)))
  · obtain ⟨v, rfl⟩ := hi
    simp only [zeroExtend_occupied]
    apply value_digit
    apply (unpackDigits_lt _ _ x _).le.trans
    exact Nat.pow_le_pow_right (by decide) (by have := width_le_twice_addressBits hn; omega)
  · rw [zeroExtend_off _ _ hi, zeroExtend_off _ _ hi, value_digit (Nat.zero_le _)]
    simp

/-- Accumulated forward error for the exact fixed-point encoding of an input word. -/
theorem forwardInput_error {n : ℕ} (hn : 2 ≤ n)
    (hcap : Fintype.card (PaddedBox a b) = capacity n) (F : Layers (PaddedBox a b) (addressBits n))
    (hf : F.Approximates (paddedIsometry a b).toLinearIsometry) (z : Bits.Word) :
    ‖recordArray (F.run (inputRecords a b cop n z) F.count) -
      paddedIsometry a b (residueOperand a b cop n z)‖ ≤ 1 / (2 : ℝ)^(40*addressBits n) := by
  let k := addressBits n
  have hk : 1 ≤ k := by
    have := width_le_twice_addressBits hn
    have := width_pos hn
    dsimp [k]; omega
  rw [← decode_inputRecords a b cop hn]
  apply hf.error hk
  rw [decode_inputRecords a b cop hn]
  apply (paddedDigit_norm a b hn (CRT.scaled a cop) _ (unpackDigits_lt _ _ z) hcap).trans
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductPhysicalStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical record arrays before and after the rounded transforms -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication DigitPacking FixedPoint ResidueFourier

noncomputable section
variable {n L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid (addressBits n) L box)
  [∀ i, NeZero (BoxFin.modulus box i)] [NeZero (∏ i, BoxFin.modulus box i)]

/-- Identify the full routed record array, including unused cells, at the transform input. -/
theorem route_physicalInput (x : Bits.Word) :
    (physicalInput hb x ∘ (BoxFin.crtSlotPerm hb).symm) ∘ BoxFin.recordIndex hb =
      inputRecords _ (BoxFin.padding box) (BoxFin.pairwise hb) n x := by
  funext i
  have h := congrFun (BoxFin.scatter_after_crt hb (unpackDigits (width n) (∏ j, BoxFin.modulus box j) x))
    (BoxFin.recordIndex hb i)
  change digitRecord _ _ = digitRecord _ _
  apply congrArg (digitRecord _)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArrays
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered stream semantics of a fixed-exponent multiplication command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint ResidueFourier
open ProductRecovery

noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} (h : Directory n)

theorem eval_comp_index (F : Program h) (r : Array n) :
    letI := BoxFin.modulus_neZero h
    eval h F r ∘ index h = F.run (r ∘ index h) F.count := by
  funext i
  exact congrArg _ ((index h).symm_apply_apply i)

theorem routed_input (z : Word) :
    letI := BoxFin.modulus_neZero h
    letI : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
    route h (input h z) ∘ index h = inputRecords _ (BoxFin.padding (box n)) (BoxFin.pairwise h) n z := by
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  exact ProductRecovery.route_physicalInput h z

theorem pointwise_order (r s : Array n) :
    letI := BoxFin.modulus_neZero h
    pointwise r s ∘ index h = productArray (r ∘ index h) (s ∘ index h) := rfl

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateAdmissible
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The admitted working domain of each physical transform call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Bits DigitPacking FixedPoint ResidueFourier ProductRecovery
noncomputable section

variable {n : ℕ} (h : Directory n)

private theorem input_bound (hn : 2 ≤ n) (z : Word) :
    letI := BoxFin.modulus_neZero h
    letI : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
    ‖residueOperand (BoxFin.modulus (box n)) (BoxFin.padding (box n)) (BoxFin.pairwise h) n z‖ ≤
      (2:ℝ)^(4*addressBits n) := by
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  exact paddedDigit_norm _ _ hn (CRT.scaled _ (BoxFin.pairwise h)) _ (unpackDigits_lt _ _ z) (BoxFin.card_padded h)

/-- The actual rounded pointwise product, after both forward executions, also
fits the initial norm range of the inverse command. -/
theorem spectral_admissible_q684_oai (hn : 2 ≤ n) (p : Plan h) (x y : Word) :
    let fw z := eval h p.forward (route h (input h z))
    Admissible h (pointwise (fw x) (fw y)) := by
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  let fw z := eval h p.forward (route h (input h z))
  change ‖recordArray (pointwise (fw x) (fw y) ∘ index h)‖ ≤ _
  rw [pointwise_order]
  dsimp only [fw]
  rw [eval_comp_index, eval_comp_index, routed_input, routed_input]
  have hk : 1 ≤ addressBits n := by have := width_pos hn; have := width_le_twice_addressBits hn; omega
  apply productArray_input_bound hk (BoxFin.card_padded h).le (ideal h)
    (residueOperand _ (BoxFin.padding (box n)) (BoxFin.pairwise h) n x)
    (residueOperand _ (BoxFin.padding (box n)) (BoxFin.pairwise h) n y) _ _
    (input_bound h hn x) (input_bound h hn y)
  · exact forwardInput_error _ _ _ hn (BoxFin.card_padded h) p.forward p.fwd_ok x
  · exact forwardInput_error _ _ _ hn (BoxFin.card_padded h) p.forward p.fwd_ok y

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.spectral_admissible_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.spectral_admissible_q684_oai
