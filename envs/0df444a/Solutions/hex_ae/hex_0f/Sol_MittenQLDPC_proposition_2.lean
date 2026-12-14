-- Prove2me | solution 1 for MittenQLDPC.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:07:39.516684+00:00
-- url     : https://prove2.me/submissions/1fb66938-a516-4f91-bf2d-bd55a509e8f0

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_ae0f33f8

variable {G : Type*} [Group G]

/-- Coefficients of the involution: `(a*)_g = a_{g⁻¹}`. -/
lemma coeff_star (a : GA G) (g : G) : (MittenQLDPC.star a).coeff g = a.coeff g⁻¹ := by
  simp only [MittenQLDPC.star, antipode, MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma star_zero' : MittenQLDPC.star (0 : GA G) = 0 := by
  ext g
  rw [coeff_star]
  rfl

/-- The binary expansion is injective. -/
lemma bvec_injective {κ : Type*} : Function.Injective (bvec : (κ → GA G) → κ × G → ZMod 2) := by
  intro u u' h
  funext i
  ext g
  exact congrFun h (i, g)

variable [Fintype G]

/-- The binary expansion is surjective. -/
lemma bvec_surjective {κ : Type*} :
    Function.Surjective (bvec : (κ → GA G) → κ × G → ZMod 2) := by
  intro f
  refine ⟨fun i => ofBin (fun g => f (i, g)), ?_⟩
  funext p
  simp [bvec, ofBin]

/-- Coefficient of a product as a convolution sum (summing over the right factor). -/
lemma coeff_mul_eq_sum (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

/-- Coefficient of a product as a convolution sum (summing over the left factor). -/
lemma coeff_mul_eq_sum' (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

variable {ι κ : Type*} [Fintype κ]

/-- `L(M) b(u) = b(M u)`. -/
lemma matL_mulVec_bvec (M : Matrix ι κ (GA G)) (u : κ → GA G) :
    matL M *ᵥ bvec u = bvec (M *ᵥ u) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matL, bvec]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coeff_mul_eq_sum]

/-- `R(M) b(v) = b(v M*)`. -/
lemma matR_mulVec_bvec (M : Matrix ι κ (GA G)) (v : κ → GA G) :
    matR M *ᵥ bvec v = bvec (v ᵥ* conjT M) := by
  funext p
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, matR, bvec, conjT]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coeff_mul_eq_sum']
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [coeff_star, mul_comm]
  simp [_root_.mul_inv_rev]

omit [Fintype G] in
/-- `(M ⊗ I) vec V = vec (M V)`. -/
lemma kron_one_mulVec_vecM {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (M : Matrix a b (GA G)) (V : Matrix b n (GA G)) :
    (M ⊗ₖ (1 : Matrix n n (GA G))) *ᵥ vecM V = vecM (M * V) := by
  funext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, vecM, Matrix.mul_apply, one_apply, Fintype.sum_prod_type]

omit [Fintype G] in
/-- `vec W (I ⊗ N)* = vec (W N*)`. -/
lemma vecM_vecMul_conjT_one_kron {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (N : Matrix a b (GA G)) (W : Matrix n b (GA G)) :
    vecM W ᵥ* conjT ((1 : Matrix n n (GA G)) ⊗ₖ N) = vecM (W * conjT N) := by
  funext ⟨i, j⟩
  simp [Matrix.vecMul, dotProduct, vecM, Matrix.mul_apply, conjT, one_apply,
    Fintype.sum_prod_type, apply_ite, star_zero']

end P2M_ae0f33f8

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r c r' c' m : ℕ}
    (M : Matrix (Fin r) (Fin c) (GA G)) (N : Matrix (Fin r') (Fin c') (GA G)) :
    Function.Bijective (bvec : (Fin c → GA G) → Fin c × G → ZMod 2) ∧
    (∀ u : Fin c → GA G, matL M *ᵥ bvec u = bvec (M *ᵥ u)) ∧
    (∀ v : Fin c → GA G, matR M *ᵥ bvec v = bvec (v ᵥ* conjT M)) ∧
    (∀ V : Matrix (Fin c) (Fin m) (GA G),
      matL (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) (GA G))) *ᵥ bvec (vecM V) = bvec (vecM (M * V))) ∧
    (∀ W : Matrix (Fin m) (Fin c') (GA G),
      matR ((1 : Matrix (Fin m) (Fin m) (GA G)) ⊗ₖ N) *ᵥ bvec (vecM W) =
        bvec (vecM (W * conjT N))) := by
  refine ⟨⟨P2M_ae0f33f8.bvec_injective, P2M_ae0f33f8.bvec_surjective⟩,
    fun u => P2M_ae0f33f8.matL_mulVec_bvec M u, fun v => P2M_ae0f33f8.matR_mulVec_bvec M v,
    fun V => ?_, fun W => ?_⟩
  · rw [P2M_ae0f33f8.matL_mulVec_bvec, P2M_ae0f33f8.kron_one_mulVec_vecM]
  · rw [P2M_ae0f33f8.matR_mulVec_bvec, P2M_ae0f33f8.vecM_vecMul_conjT_one_kron]

