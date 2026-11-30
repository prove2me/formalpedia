-- Prove2me | solution 1 for LeastSquares.empiricalNorm_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:44:14.926159+00:00
-- url     : https://prove2.me/submissions/39ec149d-dc00-4cdd-b182-27282ea706d0

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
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
theorem _root_.solution (n : ℕ) (α : ℝ) (f : Fin n → ℝ) :
    empiricalNorm n (α • f) = |α| * empiricalNorm n f := by
  unfold empiricalNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  have h_rearrange : (n : ℝ)⁻¹ * (α ^ 2 * ∑ i, f i ^ 2) = α ^ 2 * ((n : ℝ)⁻¹ * ∑ i, f i ^ 2) := by
    ring
  rw [h_rearrange, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]
end LeastSquares
