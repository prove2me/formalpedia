-- Prove2me | solution 1 for LeastSquares.empiricalNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:58.023137+00:00
-- url     : https://prove2.me/submissions/343f951e-efaa-4a5c-849b-0fbc3ee7c24d

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_4d.hex_3b.Thm_LeastSquares_euclidean_norm_sq
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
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
theorem _root_.solution (n : ℕ) (a b : Fin n → ℝ) :
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (a i + b i)^2) ≤
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (a i)^2) + Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (b i)^2) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hn_pos)
  have h_factor : ∀ f : Fin n → ℝ, Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (f i)^2) =
      Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (∑ i, (f i)^2) := fun f => by
    rw [Real.sqrt_mul hn_inv_nonneg]
  rw [h_factor (fun i => a i + b i), h_factor a, h_factor b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let a' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm a
  let b' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm b
  have ha_norm : Real.sqrt (∑ i, (a i)^2) = ‖a'‖ := by rw [euclidean_norm_sq]; congr 1
  have hb_norm : Real.sqrt (∑ i, (b i)^2) = ‖b'‖ := by rw [euclidean_norm_sq]; congr 1
  have hab_norm : Real.sqrt (∑ i, (a i + b i)^2) = ‖a' + b'‖ := by rw [euclidean_norm_sq]; congr 1
  rw [ha_norm, hb_norm, hab_norm]
  exact norm_add_le a' b'
end LeastSquares
