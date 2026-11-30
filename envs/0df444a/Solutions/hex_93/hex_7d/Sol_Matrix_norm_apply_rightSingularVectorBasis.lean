-- Prove2me | solution 1 for Matrix.norm_apply_rightSingularVectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:21.187242+00:00
-- url     : https://prove2.me/submissions/eac8795f-bf79-4bc1-8aae-47e58dc91e3c

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_cb.hex_ff.Thm_Matrix_singularValues_nonneg
import Theorems.hex_96.hex_14.Thm_Matrix_adjoint_comp_self_apply_rightSingularVectorBasis
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    ‖A.toEuclideanLin (A.rightSingularVectorBasis i)‖ = A.singularValues i := by
  refine (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg i)).mp ?_
  calc
    ‖A.toEuclideanLin (A.rightSingularVectorBasis i)‖ ^ 2 =
        RCLike.re (inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
          (A.toEuclideanLin (A.rightSingularVectorBasis i))) := by
      exact norm_sq_eq_re_inner (𝕜 := 𝕜) _
    _ = RCLike.re (inner 𝕜
          ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
            (A.rightSingularVectorBasis i))
          (A.rightSingularVectorBasis i)) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    _ = RCLike.re (inner 𝕜
          (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i)
          (A.rightSingularVectorBasis i)) := by
      rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = A.singularValues i ^ 2 := by
      simp [inner_smul_left, OrthonormalBasis.norm_eq_one, RCLike.ofReal_pow]
end Matrix
