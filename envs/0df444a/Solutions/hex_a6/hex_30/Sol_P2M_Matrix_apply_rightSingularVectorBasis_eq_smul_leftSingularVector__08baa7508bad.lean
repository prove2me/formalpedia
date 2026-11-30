-- Prove2me | solution 1 for P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:25.388677+00:00
-- url     : https://prove2.me/submissions/864fe675-82cc-42aa-b922-49cd21f72d62

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_06.hex_db.Thm_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector
import Theorems.hex_f0.hex_ef.Thm_Matrix_apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by
  by_cases hi : A.singularValues i = 0
  · rw [A.apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero hi]
    rw [hi]
    simp
  · exact A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector hi
end Matrix
