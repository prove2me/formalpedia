-- Prove2me | solution 1 for LeastSquares.linear_minimax_rate_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:01.55686+00:00
-- url     : https://prove2.me/submissions/c42412d1-d794-46c7-a45e-45e71d0ed5f7

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_5b.hex_ba.Thm_LeastSquares_linear_shiftedClass_isStarShaped
import Theorems.hex_a5.hex_65.Thm_P2M_LeastSquares_linear___star_pos_2d2fd5907b17
import Theorems.hex_57.hex_df.Thm_LeastSquares_linear_critical_inequality
import Theorems.hex_98.hex_3f.Thm_LeastSquares_linear_empiricalSphere_nonempty
import Theorems.hex_b0.hex_2d.Thm_LeastSquares_linear_integrable_at_radius
import Theorems.hex_62.hex_6c.Thm_LeastSquares_linear_bddAbove_at_radius
import Theorems.hex_7f.hex_6c.Thm_LeastSquares_master_error_bound


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hinj : Function.Injective (designMatrixMul M.x))
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * (linear_δ_star M.σ d n)^2}).toReal ≥
      1 - exp (-n * (linear_δ_star M.σ d n)^2 / (2 * M.σ^2)) := by
  have hδ_pos := linear_δ_star_pos M.hσ_pos hd hn
  -- Apply master_error_bound
  set δ_star := linear_δ_star M.σ d n
  have hCI := linear_critical_inequality hn hd M.x M.σ M.hσ_pos hinj hf_star
  have hH_star := linear_shiftedClass_isStarShaped hf_star
  have h_sqrt_eq : Real.sqrt (δ_star * δ_star) = δ_star := by
    rw [← sq]
    exact Real.sqrt_sq (le_of_lt hδ_pos)
  have hne : (empiricalSphere n (shiftedClass (linearPredictorClass d) M.f_star) (Real.sqrt (δ_star * δ_star)) M.x).Nonempty := by
    rw [h_sqrt_eq]
    exact linear_empiricalSphere_nonempty hn hd M.x hδ_pos hinj hf_star
  have hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) := by
    rw [h_sqrt_eq]
    exact linear_integrable_at_radius M.x hδ_pos hf_star
  have hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      δ_star M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) :=
    linear_integrable_at_radius M.x hδ_pos hf_star
  have hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|} := by
    rw [h_sqrt_eq]
    exact linear_bddAbove_at_radius hn M.x hδ_pos hf_star
  have h_master := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_pos
    hCI hH_star δ_star (le_refl δ_star) f_hat hf_hat hne hint_u hint_δ hbdd
  -- Convert using sq = mul self
  have h_sq_eq : δ_star^2 = δ_star * δ_star := sq δ_star
  have h_bound_eq : 16 * δ_star^2 = 16 * δ_star * δ_star := by rw [h_sq_eq]; ring
  have h_exp_eq : -n * δ_star^2 / (2 * M.σ^2) = -n * δ_star * δ_star / (2 * M.σ^2) := by
    rw [h_sq_eq]; ring
  rw [h_bound_eq, h_exp_eq]
  exact h_master
end LeastSquares
