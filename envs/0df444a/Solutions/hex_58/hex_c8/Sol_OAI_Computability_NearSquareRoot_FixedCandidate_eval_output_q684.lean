-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.eval_output_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:13.724467+00:00
-- url     : https://prove2.me/submissions/658d975a-460e-4856-aa66-97cb939a2927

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
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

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

/-- The flattened forward/pointwise/inverse/scale commands supply precisely the
post-transform input of the physical mask and carry readout. -/
theorem eval_output_q684_oai (F J : Program h) (x y : Word) :
    let fs z := eval h F (route h (input h z))
    let p := rescale n (eval h J (pointwise (fs x) (fs y)))
    letI := BoxFin.modulus_neZero h
    letI : NeZero (directoryVolume (addressBits n)) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
    p = scaledLayerRecords h F J x y := by
  dsimp only
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  let fs z := eval h F (route h (input h z))
  change rescale n (fun j => J.run (pointwise (fs x) (fs y) ∘ index h) J.count ((index h).symm j)) = _
  rw [pointwise_order]
  dsimp only [fs]
  rw [eval_comp_index, eval_comp_index, routed_input, routed_input]
  rfl

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.eval_output_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.eval_output_q684_oai
