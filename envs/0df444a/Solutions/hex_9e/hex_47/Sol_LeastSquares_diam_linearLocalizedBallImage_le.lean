-- Prove2me | solution 1 for LeastSquares.diam_linearLocalizedBallImage_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:43.327729+00:00
-- url     : https://prove2.me/submissions/a6517659-6bac-4518-8f37-38aac7bff45d

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Theorems.hex_1e.hex_72.Thm_LeastSquares_linearLocalizedBallImage_eq
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_cc.hex_cf.Thm_LeastSquares_designMatrixMul_apply
import Theorems.hex_9b.hex_03.Thm_LeastSquares_empiricalNorm_linear
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.diam (linearLocalizedBallImage n d δ x) ≤ 2 * δ := by
  apply Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ 2 * δ)
  intro v₁ hv₁ v₂ hv₂
  -- Unfold the image membership
  rw [linearLocalizedBallImage_eq hn x δ] at hv₁ hv₂
  obtain ⟨θ₁, hθ₁_norm, rfl⟩ := hv₁
  obtain ⟨θ₂, hθ₂_norm, rfl⟩ := hv₂
  -- dist(v₁, v₂) = empiricalNorm of difference
  show empiricalNorm n (fun i => @inner ℝ _ _ θ₁ (x i) - @inner ℝ _ _ θ₂ (x i)) ≤ 2 * δ
  -- The difference is ⟨θ₁ - θ₂, ·⟩
  have h_diff : (fun i => @inner ℝ _ _ θ₁ (x i) - @inner ℝ _ _ θ₂ (x i)) =
      (fun i => @inner ℝ _ _ (θ₁ - θ₂) (x i)) := by
    ext i
    simp only [inner_sub_left]
  rw [h_diff, empiricalNorm_linear x (θ₁ - θ₂)]
  -- Use triangle inequality on ‖X(θ₁ - θ₂)‖
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_inv_nonneg : 0 ≤ (n : ℝ)⁻¹.sqrt := Real.sqrt_nonneg _
  -- ‖X(θ₁ - θ₂)‖ = ‖Xθ₁ - Xθ₂‖ ≤ ‖Xθ₁‖ + ‖Xθ₂‖
  have h_linear : designMatrixMul x (θ₁ - θ₂) = designMatrixMul x θ₁ - designMatrixMul x θ₂ := by
    ext i
    simp only [designMatrixMul_apply, inner_sub_left]
    rfl
  have h_norm_bound : ‖designMatrixMul x (θ₁ - θ₂)‖ ≤ ‖designMatrixMul x θ₁‖ + ‖designMatrixMul x θ₂‖ := by
    rw [h_linear]
    exact norm_sub_le _ _
  calc (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x (θ₁ - θ₂)‖
      ≤ (n : ℝ)⁻¹.sqrt * (‖designMatrixMul x θ₁‖ + ‖designMatrixMul x θ₂‖) := by
        apply mul_le_mul_of_nonneg_left h_norm_bound hsqrt_inv_nonneg
      _ = (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x θ₁‖ + (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x θ₂‖ := by ring
      _ ≤ δ + δ := by
        apply add_le_add
        · -- (n⁻¹).sqrt * ‖Xθ₁‖ ≤ δ
          rw [Real.sqrt_inv n, mul_comm, ← div_eq_mul_inv]
          rw [div_le_iff₀' hsqrt_pos]
          rw [mul_comm]
          exact hθ₁_norm
        · -- (n⁻¹).sqrt * ‖Xθ₂‖ ≤ δ
          rw [Real.sqrt_inv n, mul_comm, ← div_eq_mul_inv]
          rw [div_le_iff₀' hsqrt_pos]
          rw [mul_comm]
          exact hθ₂_norm
      _ = 2 * δ := by ring
end LeastSquares
