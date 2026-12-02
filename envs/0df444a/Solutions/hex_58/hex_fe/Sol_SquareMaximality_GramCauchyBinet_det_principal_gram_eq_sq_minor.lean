-- Prove2me | solution 1 for SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:32:03.212954+00:00
-- url     : https://prove2.me/submissions/5ded4783-c2d4-40eb-8571-4a2778bf66e8

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
namespace SquareMaximality.GramCauchyBinet
theorem _root_.solution
    [Fintype I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) (s : Finset E) (e : ↑s ≃ I) :
    Matrix.det ((Bᵀ * B).submatrix
      (Subtype.val : s → E) (Subtype.val : s → E)) =
      Matrix.det (B.submatrix e Subtype.val) ^ 2 := by
  let C : Matrix s s R := B.submatrix e Subtype.val
  have hmatrix :
      (Bᵀ * B).submatrix
          (Subtype.val : s → E) (Subtype.val : s → E) =
        Cᵀ * C := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, C]
    exact (e.sum_comp (fun i ↦ B i x.1 * B i y.1)).symm
  rw [hmatrix, Matrix.det_mul, Matrix.det_transpose, pow_two]
end SquareMaximality.GramCauchyBinet
