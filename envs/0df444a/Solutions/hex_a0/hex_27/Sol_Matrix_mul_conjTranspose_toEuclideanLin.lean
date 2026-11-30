-- Prove2me | solution 1 for Matrix.mul_conjTranspose_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:09.788809+00:00
-- url     : https://prove2.me/submissions/47219fa3-0703-48da-a6f2-66eb33838617

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution [DecidableEq m] (A : Matrix m n 𝕜) :
    (A * Aᴴ).toEuclideanLin = A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using Matrix.toLin_mul
    (v₁ := (EuclideanSpace.basisFun m 𝕜).toBasis)
    (v₂ := (EuclideanSpace.basisFun n 𝕜).toBasis)
    (v₃ := (EuclideanSpace.basisFun m 𝕜).toBasis) A Aᴴ
end Matrix
