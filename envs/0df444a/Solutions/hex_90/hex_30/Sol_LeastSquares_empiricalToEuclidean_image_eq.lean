-- Prove2me | solution 1 for LeastSquares.empiricalToEuclidean_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:16.596933+00:00
-- url     : https://prove2.me/submissions/801a9508-1dbe-4c39-bfa2-7e8d8be34641

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_b8.hex_7e.Thm_LeastSquares_mem_euclideanLocalizedBall_iff
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_cc.hex_cf.Thm_LeastSquares_designMatrixMul_apply
import Theorems.hex_1e.hex_72.Thm_LeastSquares_linearLocalizedBallImage_eq
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    empiricalToEuclidean n '' linearLocalizedBallImage n d δ x =
    euclideanLocalizedBall n d δ x := by
  ext v
  rw [Set.mem_image, mem_euclideanLocalizedBall_iff hn x δ v]
  constructor
  · -- Forward: v ∈ image → v ∈ euclideanLocalizedBall
    rintro ⟨w, hw, rfl⟩
    rw [linearLocalizedBallImage_eq hn x δ] at hw
    obtain ⟨θ, hθ_norm, rfl⟩ := hw
    use θ
    constructor
    · -- empiricalToEuclidean (fun i => ⟨θ, x i⟩) = designMatrixMul x θ
      ext i
      simp only [designMatrixMul_apply]; rfl
    · -- ‖designMatrixMul x θ‖ ≤ δ * √n
      have heq : empiricalToEuclidean n (fun i => @inner ℝ _ _ θ (x i)) = designMatrixMul x θ := by
        ext i
        simp only [designMatrixMul_apply]; rfl
      rw [heq]
      exact hθ_norm
  · -- Backward: v ∈ euclideanLocalizedBall → v ∈ image
    rintro ⟨θ, rfl, hball⟩
    use fun i => @inner ℝ _ _ θ (x i)
    constructor
    · rw [linearLocalizedBallImage_eq hn x δ]
      exact ⟨θ, hball, rfl⟩
    · ext i
      simp only [designMatrixMul_apply]; rfl
end LeastSquares
