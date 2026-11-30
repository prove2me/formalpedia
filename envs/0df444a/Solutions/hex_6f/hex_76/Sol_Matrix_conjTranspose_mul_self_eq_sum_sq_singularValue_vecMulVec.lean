-- Prove2me | solution 1 for Matrix.conjTranspose_mul_self_eq_sum_sq_singularValue_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:54.104238+00:00
-- url     : https://prove2.me/submissions/362969ab-bf0d-4d16-9b92-dc15e64d6ea8

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_c2.hex_e9.Thm_Matrix_conjTranspose_mul_self_toEuclideanLin
import Theorems.hex_1d.hex_fd.Thm_Matrix_vecMulVec_star_toEuclideanLin_eq_rankOne
import Theorems.hex_42.hex_47.Thm_Matrix_adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution [DecidableEq m]
    (A : Matrix m n 𝕜) :
    Aᴴ * A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.rightSingularVectorBasis i) (star (A.rightSingularVectorBasis i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [A.conjTranspose_mul_self_toEuclideanLin]
  rw [A.adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl
end Matrix
