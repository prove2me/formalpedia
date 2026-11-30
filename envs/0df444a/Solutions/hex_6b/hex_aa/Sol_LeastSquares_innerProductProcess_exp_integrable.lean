-- Prove2me | solution 1 for LeastSquares.innerProductProcess_exp_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:38.217582+00:00
-- url     : https://prove2.me/submissions/cddeb583-a12d-47ca-907f-f1d9a424b2f1

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_55.hex_f1.Thm_LeastSquares_innerProductProcess_sub
import Theorems.hex_33.hex_aa.Thm_GaussianMeasure_integrable_exp_mul_linear_stdGaussianPi
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (l : ℝ) :
    Integrable (fun w => Real.exp (l * (innerProductProcess n v₁ w - innerProductProcess n v₂ w)))
      (stdGaussianPi n) := by
  have h_eq : ∀ w, innerProductProcess n v₁ w - innerProductProcess n v₂ w =
      innerProductProcess n (v₁ - v₂) w := innerProductProcess_sub n v₁ v₂
  simp_rw [h_eq]
  -- The exponent is a linear combination of Gaussians, so exp is integrable
  -- Use integrable_exp_mul_linear_stdGaussianPi from GaussianConcentration.lean
  unfold innerProductProcess
  -- l * (n⁻¹ * ∑ wᵢ dᵢ) = l * ∑ (n⁻¹ * dᵢ) * wᵢ, which matches the linear form
  -- Set d = v₁ - v₂ and a = n⁻¹ * d
  set d : EmpiricalSpace n := v₁ - v₂
  set a : Fin n → ℝ := fun i => (n : ℝ)⁻¹ * d i with ha_def
  have h_rewrite : ∀ w : Fin n → ℝ, l * ((n : ℝ)⁻¹ * ∑ i, w i * d i) = l * ∑ i, a i * w i := by
    intro w
    simp only [ha_def]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [h_rewrite]
  exact integrable_exp_mul_linear_stdGaussianPi a l
end LeastSquares
