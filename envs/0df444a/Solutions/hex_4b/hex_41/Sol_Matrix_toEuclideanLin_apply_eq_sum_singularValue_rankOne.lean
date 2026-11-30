-- Prove2me | solution 1 for Matrix.toEuclideanLin_apply_eq_sum_singularValue_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:29.549247+00:00
-- url     : https://prove2.me/submissions/80a1830d-66aa-4301-9b33-971ceedc5f1e

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_b9.hex_c9.Thm_Matrix_toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.rightSingularVectorBasis i)) x := by
  rw [A.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector x]
  simp only [OrthonormalBasis.repr_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change
    inner 𝕜 (A.rightSingularVectorBasis i) x •
        (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) =
      ((A.singularValues i : ℝ) : 𝕜) •
        (inner 𝕜 (A.rightSingularVectorBasis i) x • A.leftSingularVector i)
  rw [smul_smul, smul_smul]
  exact congrArg (fun c : 𝕜 ↦ c • A.leftSingularVector i) (mul_comm _ _)
end Matrix
