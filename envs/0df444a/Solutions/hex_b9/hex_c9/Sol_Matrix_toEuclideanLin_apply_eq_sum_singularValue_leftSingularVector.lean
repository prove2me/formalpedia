-- Prove2me | solution 1 for Matrix.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:04.412316+00:00
-- url     : https://prove2.me/submissions/158d230f-d8c5-4cee-b22a-0b6a595926ff

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_a6.hex_30.Thm_P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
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
        A.rightSingularVectorBasis.repr x i •
          (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
  calc
    A.toEuclideanLin x =
        A.toEuclideanLin
          (∑ i : Fin (Fintype.card n),
            A.rightSingularVectorBasis.repr x i • A.rightSingularVectorBasis i) := by
      rw [A.rightSingularVectorBasis.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            A.toEuclideanLin (A.rightSingularVectorBasis i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector' i]
end Matrix
