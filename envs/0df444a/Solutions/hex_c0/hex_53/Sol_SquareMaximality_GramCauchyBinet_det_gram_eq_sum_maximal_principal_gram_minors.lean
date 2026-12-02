-- Prove2me | solution 1 for SquareMaximality.GramCauchyBinet.det_gram_eq_sum_maximal_principal_gram_minors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:32:22.572681+00:00
-- url     : https://prove2.me/submissions/dc7462a6-e17d-40d4-9de9-6da8aa8c4d9d

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Theorems.hex_e3.hex_66.Thm_SquareMaximality_GramCauchyBinet_polynomial_gram_identity

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
namespace SquareMaximality.GramCauchyBinet
theorem _root_.solution
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (B * Bᵀ) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card I),
        Matrix.det ((Bᵀ * B).submatrix
          (Subtype.val : s → E) (Subtype.val : s → E)) := by
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (Fintype.card I))
    (polynomial_gram_identity B)
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at hcoeff
  have huniv :
      Matrix.det ((B * Bᵀ).submatrix
        (Subtype.val : ↑(Finset.univ : Finset I) → I)
        (Subtype.val : ↑(Finset.univ : Finset I) → I)) =
        Matrix.det (B * Bᵀ) := by
    let e : ↑(Finset.univ : Finset I) ≃ I :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    exact Matrix.det_submatrix_equiv_self e (B * Bᵀ)
  have hpowerset :
      Finset.univ.powersetCard (Fintype.card I) =
        ({Finset.univ} : Finset (Finset I)) := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset I)
  rw [hpowerset, Finset.sum_singleton, huniv] at hcoeff
  exact hcoeff
end SquareMaximality.GramCauchyBinet
