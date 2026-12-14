-- Prove2me | solution 1 for MittenQLDPC.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:28:27.678005+00:00
-- url     : https://prove2.me/submissions/035d2735-9c26-4151-b2d9-9624e6356966

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_6a792ef7

variable {G : Type*} [Group G]

/-- Coefficients of the involution: `(a*)_g = a_{g⁻¹}`. -/
lemma coeff_star (a : GA G) (g : G) : (MittenQLDPC.star a).coeff g = a.coeff g⁻¹ := by
  simp only [MittenQLDPC.star, antipode, MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

variable {m n p : Type*} [DecidableEq p]

lemma matL_kron_one (A : Matrix m n (GA G)) (i : m) (j : p) (y : G) (k : n) (l : p) (g : G) :
    matL (A ⊗ₖ (1 : Matrix p p (GA G))) ((i, j), y) ((k, l), g) =
      if j = l then (A i k).coeff (y * g⁻¹) else 0 := by
  simp only [matL, kronecker_apply, one_apply, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

lemma matR_one_kron (B : Matrix m n (GA G)) (i : p) (j : m) (y : G) (k : p) (l : n) (g : G) :
    matR ((1 : Matrix p p (GA G)) ⊗ₖ B) ((i, j), y) ((k, l), g) =
      if i = k then (B j l).coeff (y⁻¹ * g) else 0 := by
  simp only [matR, kronecker_apply, one_apply, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

lemma conjT_apply (M : Matrix m n (GA G)) (i : n) (j : m) :
    conjT M i j = MittenQLDPC.star (M j i) := rfl

end P2M_6a792ef7

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    lpHX A B * (lpHZ A B)ᵀ = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  unfold lpHX lpHZ
  rw [transpose_fromCols, fromCols_mul_fromRows]
  ext ⟨⟨i, j⟩, y⟩ ⟨⟨k, l⟩, x⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type, P2M_6a792ef7.matL_kron_one, P2M_6a792ef7.matR_one_kron,
    P2M_6a792ef7.conjT_apply, P2M_6a792ef7.coeff_star, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, if_true]
  have hsum : ∑ g : G, (B l j).coeff (y⁻¹ * g)⁻¹ * (A i k).coeff (x * g⁻¹)⁻¹ =
      ∑ g : G, (A i k).coeff (y * g⁻¹) * (B l j).coeff (x⁻¹ * g) := by
    refine Fintype.sum_equiv
      ⟨fun g => x * g⁻¹ * y, fun h => y * h⁻¹ * x, fun g => by group, fun h => by group⟩ _ _ ?_
    intro g
    simp only [Equiv.coe_fn_mk]
    rw [mul_comm]
    congr 2 <;> group
  rw [hsum, h2]

