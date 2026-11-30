-- Prove2me | solution 1 for Matrix.eq_leftSingularMatrix_mul_diagonal_mul_conjTranspose_rightSingularMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:49.684814+00:00
-- url     : https://prove2.me/submissions/8af8e1da-0b33-418e-83ac-cb7fa4528670

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_13.hex_84.Thm_Matrix_eq_sum_singularValue_vecMulVec
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) :
    A =
      A.leftSingularMatrix * A.singularValueDiagonalMatrix *
        A.rightSingularMatrixᴴ := by
  nth_rw 1 [A.eq_sum_singularValue_vecMulVec]
  ext a b
  simp [leftSingularMatrix, singularValueDiagonalMatrix, rightSingularMatrix,
    Matrix.mul_apply, Matrix.diagonal, sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Basis.toMatrix_apply, EuclideanSpace.basisFun_repr, RCLike.real_smul_eq_coe_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring
end Matrix
