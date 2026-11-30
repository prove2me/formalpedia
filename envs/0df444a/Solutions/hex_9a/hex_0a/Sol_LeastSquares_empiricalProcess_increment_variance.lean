-- Prove2me | solution 1 for LeastSquares.empiricalProcess_increment_variance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:41.306374+00:00
-- url     : https://prove2.me/submissions/a786eaa3-e192-4d3b-bb10-60aab67d0aa3

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) :
    ∑ i, ((n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i))^2 =
    (empiricalNorm n (diffValues n x g₁ g₂))^2 / n := by
  rw [empiricalNorm_sq n (diffValues n x g₁ g₂)]
  -- Expand LHS: ∑ (n⁻¹ * d_i)² = ∑ n⁻² * d_i² = n⁻² * ∑ d_i²
  have h_lhs : ∑ i, ((n : ℝ)⁻¹ * diffValues n x g₁ g₂ i)^2 =
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i, (diffValues n x g₁ g₂ i)^2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [h_lhs, div_eq_mul_inv]
  ring
end LeastSquares
