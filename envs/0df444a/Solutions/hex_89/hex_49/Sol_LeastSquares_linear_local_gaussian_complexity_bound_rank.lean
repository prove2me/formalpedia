-- Prove2me | solution 1 for LeastSquares.linear_local_gaussian_complexity_bound_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:59.006601+00:00
-- url     : https://prove2.me/submissions/dd5f7f67-59d0-4d40-bbb6-2d259ef18488

import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Theorems.hex_3b.hex_06.Thm_LeastSquares_linearEntropyIntegralENNReal_rank_ne_top
import Theorems.hex_2e.hex_05.Thm_LeastSquares_linearEntropyIntegral_rank_le
import Theorems.hex_09.hex_bf.Thm_LeastSquares_linearLocalizedBallImage_eq_empiricalImage
import Theorems.hex_14.hex_fa.Thm_LeastSquares_linearLocalizedBallImage_totallyBounded
import Theorems.hex_c5.hex_e7.Thm_LeastSquares_linearPredictorClass_isStarShaped
import Theorems.hex_df.hex_10.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_neg
import Theorems.hex_ac.hex_8a.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_pos
import Theorems.hex_99.hex_c9.Thm_LeastSquares_linear_innerProductProcess_continuous
import Theorems.hex_3c.hex_0b.Thm_LeastSquares_local_gaussian_complexity_bound


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (n d : ℕ) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    LocalGaussianComplexity n (linearPredictorClass d) δ x ≤
    (96 * Real.sqrt 2) * δ * Real.sqrt (designMatrixRank x) / Real.sqrt n := by
  -- Step 1: Apply local_gaussian_complexity_bound
  have h1 := local_gaussian_complexity_bound n hn (linearPredictorClass d) δ hδ x
    linearPredictorClass_isStarShaped
    (by rw [← linearLocalizedBallImage_eq_empiricalImage]; exact linearLocalizedBallImage_totallyBounded hn x δ)
    (by rw [← linearLocalizedBallImage_eq_empiricalImage]; exact linearEntropyIntegralENNReal_rank_ne_top hn x hδ hr)
    (fun w => by rw [← linearLocalizedBallImage_eq_empiricalImage]; exact linear_innerProductProcess_continuous x w)
    (linear_empiricalProcess_sup_integrable_pos hn x hδ)
    (linear_empiricalProcess_sup_integrable_neg hn x hδ)
  -- Step 2: Get the entropy integral bound using rank
  have h2 := linearEntropyIntegral_rank_le hn x hδ hr
  -- Step 3: Connect linearEntropyIntegral to entropyIntegral
  have heq : linearEntropyIntegral n d δ (2*δ) x =
      entropyIntegral (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) (2*δ) := by
    unfold linearEntropyIntegral
    rw [← linearLocalizedBallImage_eq_empiricalImage]
  rw [heq] at h2
  -- Step 4: Combine bounds
  calc LocalGaussianComplexity n (linearPredictorClass d) δ x
      ≤ (24 * Real.sqrt 2) / Real.sqrt n *
          entropyIntegral (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) (2*δ) := h1
    _ ≤ (24 * Real.sqrt 2) / Real.sqrt n * (4 * δ * Real.sqrt (designMatrixRank x)) := by
        apply mul_le_mul_of_nonneg_left (le_of_lt h2)
        apply div_nonneg _ (Real.sqrt_nonneg n)
        apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (Real.sqrt_nonneg 2)
    _ = (96 * Real.sqrt 2) * δ * Real.sqrt (designMatrixRank x) / Real.sqrt n := by ring
end LeastSquares
