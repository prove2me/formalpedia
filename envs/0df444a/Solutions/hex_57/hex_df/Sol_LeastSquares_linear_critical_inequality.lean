-- Prove2me | solution 1 for LeastSquares.linear_critical_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:09.483161+00:00
-- url     : https://prove2.me/submissions/42938470-e56f-425a-86b4-05058ee8f57f

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_a5.hex_65.Thm_P2M_LeastSquares_linear___star_pos_2d2fd5907b17
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_f7.hex_e6.Thm_LeastSquares_linear_local_gaussian_complexity_bound
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (hσ : 0 < σ)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    satisfiesCriticalInequality n σ (linear_δ_star σ d n)
      (shiftedClass (linearPredictorClass d) f_star) x := by
  -- Use shiftedClass_eq_self_of_linear to simplify
  rw [shiftedClass_eq_self_of_linear hf_star]
  -- Unfold the critical inequality
  unfold satisfiesCriticalInequality
  -- Get the local Gaussian complexity bound
  have h_bound := linear_local_gaussian_complexity_bound n d hn hd x
    (linear_δ_star_pos hσ hd hn) hinj
  -- Setup positivity facts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos := linear_δ_star_pos hσ hd hn
  have hδ_ne : linear_δ_star σ d n ≠ 0 := ne_of_gt hδ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hsqrtn_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrtn
  -- LHS: G_n(δ_star) / δ_star ≤ C₁ * √d / √n
  have h_lhs : LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
      (linear_δ_star σ d n) ≤ linear_C1 * Real.sqrt d / Real.sqrt n := by
    calc LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
          (linear_δ_star σ d n)
        ≤ ((96 * Real.sqrt 2) * (linear_δ_star σ d n) * Real.sqrt d / Real.sqrt n) /
            (linear_δ_star σ d n) := by
          apply div_le_div_of_nonneg_right h_bound (le_of_lt hδ_pos)
      _ = (96 * Real.sqrt 2) * Real.sqrt d / Real.sqrt n := by
          field_simp
      _ = linear_C1 * Real.sqrt d / Real.sqrt n := rfl
  -- RHS: δ_star / (2σ) = C₁ * √d / √n
  have h_rhs : linear_δ_star σ d n / (2 * σ) = linear_C1 * Real.sqrt d / Real.sqrt n := by
    unfold linear_δ_star
    field_simp
  -- Combine
  calc LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
        (linear_δ_star σ d n)
      ≤ linear_C1 * Real.sqrt d / Real.sqrt n := h_lhs
    _ = linear_δ_star σ d n / (2 * σ) := h_rhs.symm
end LeastSquares
