-- Prove2me | solution 1 for LeastSquares.linear_empiricalProcess_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:24.616163+00:00
-- url     : https://prove2.me/submissions/cdc38ef9-a01c-41c3-8e69-6baa293c6e3a

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_4a.hex_63.Thm_LeastSquares_empiricalProcess_le_delta_norm
import Theorems.hex_53.hex_f4.Thm_LeastSquares_euclideanNorm_nonneg
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|) (w : Fin n → ℝ) :
    BddAbove (Set.range fun g => ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x),
      transform (empiricalProcess n x g w)) := by
  use δ / Real.sqrt n * euclideanNorm n w
  intro r hr; simp only [Set.mem_range] at hr; obtain ⟨g, rfl⟩ := hr
  by_cases hg : g ∈ localizedBall (linearPredictorClass d) δ x
  · simp only [ciSup_pos hg]
    calc transform (empiricalProcess n x g w) ≤ |empiricalProcess n x g w| := h_transform _
      _ ≤ δ / Real.sqrt n * euclideanNorm n w := empiricalProcess_le_delta_norm n hn x (linearPredictorClass d) δ hδ g hg w
  · rw [ciSup_neg hg, Real.sSup_empty]
    apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
end LeastSquares
