-- Prove2me | solution 1 for HansonWright.abs_quadraticForm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:39.611001+00:00
-- url     : https://prove2.me/submissions/7ede2a3a-80fa-42fa-8095-391cb24e85c0

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hx : ∀ i, |x i| ≤ K) :
    |quadraticForm A x| ≤ K ^ 2 * entrywiseL1Norm A := by
  unfold quadraticForm entrywiseL1Norm
  calc |∑ i, ∑ j, A i j * x i * x j|
      ≤ ∑ i, |∑ j, A i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * x i * x j| := by
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| * K ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc |A i j * x i * x j|
            = |A i j| * |x i| * |x j| := by rw [abs_mul, abs_mul]
          _ ≤ |A i j| * K * K := by
              have hprod : |x i| * |x j| ≤ K * K :=
                mul_le_mul (hx i) (hx j) (abs_nonneg _) hK
              calc |A i j| * |x i| * |x j|
                  = |A i j| * (|x i| * |x j|) := by ring
                _ ≤ |A i j| * (K * K) :=
                    mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
                _ = |A i j| * K * K := by ring
          _ = |A i j| * K ^ 2 := by ring
    _ = K ^ 2 * ∑ i, ∑ j, |A i j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
end HansonWright
