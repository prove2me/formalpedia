-- Prove2me | solution 1 for LeastSquares.empiricalNorm_smul_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:23.081742+00:00
-- url     : https://prove2.me/submissions/f5cbe8ea-8211-40ae-93b7-e6ab88190fec

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) :
    empiricalNorm n (fun i => c * @inner ℝ _ _ θ (x i)) =
    c * empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) := by
  unfold empiricalNorm
  have h_sq : ∀ i, (c * @inner ℝ _ _ θ (x i))^2 = c^2 * (@inner ℝ _ _ θ (x i))^2 := by
    intro i; ring
  simp_rw [h_sq]
  rw [← Finset.mul_sum]
  -- Goal: √(n⁻¹ * (c² * ∑ i, inner θ (x i)²)) = c * √(n⁻¹ * ∑ i, inner θ (x i)²)
  have h_assoc : (n : ℝ)⁻¹ * (c^2 * ∑ i : Fin n, (@inner ℝ _ _ θ (x i))^2) =
      c^2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (@inner ℝ _ _ θ (x i))^2) := by ring
  rw [h_assoc]
  rw [Real.sqrt_mul (sq_nonneg c)]
  rw [Real.sqrt_sq hc]
end LeastSquares
