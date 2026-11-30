-- Prove2me | solution 1 for LeastSquares.process_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:58.885554+00:00
-- url     : https://prove2.me/submissions/83be48b1-27b9-40b4-9755-3ea95a37edea

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {w : Fin n → ℝ} {h : X → ℝ} {x : Fin n → X} {α : ℝ} :
    α * ((n : ℝ)⁻¹ * ∑ i, w i * h (x i)) =
    (n : ℝ)⁻¹ * ∑ i, w i * (α • h) (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  -- Goal: α * (n⁻¹ * Σ wᵢh(xᵢ)) = n⁻¹ * Σ wᵢ(α * h(xᵢ))
  have h1 : ∀ i, w i * (α * h (x i)) = α * (w i * h (x i)) := fun i => by ring
  simp only [h1]
  rw [← Finset.mul_sum]
  ring
end LeastSquares
