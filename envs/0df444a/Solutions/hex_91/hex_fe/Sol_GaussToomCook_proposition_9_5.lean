-- Prove2me | solution 1 for GaussToomCook.proposition_9_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:24:34.505981+00:00
-- url     : https://prove2.me/submissions/222e0d5b-1d2b-43c8-8dc9-a6237d71b37d

import Mathlib
import Definitions.hex_b8.hex_bc.Def_GaussToomCook_Nr
import Definitions.hex_37.hex_39.Def_GaussToomCook_IsEvalPoints
import Definitions.hex_8c.hex_c4.Def_GaussToomCook_vandMatrix
import Definitions.hex_aa.hex_16.Def_GaussToomCook_IsSmithNF

open GaussToomCook

namespace P2M_91fec412

open Matrix Module

def gEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv z := by simp
  right_inv f := by ext i; fin_cases i <;> simp

noncomputable def gBasis : Basis (Fin 2) ℤ GaussianInt := Basis.ofEquivFun gEquiv

lemma gBasis_repr (x : GaussianInt) (i : Fin 2) : gBasis.repr x i = ![x.re, x.im] i := by
  simp [gBasis, Basis.ofEquivFun_repr_apply, gEquiv]

lemma gBasis_zero : gBasis 0 = 1 := by
  rw [gBasis, Basis.coe_ofEquivFun]
  ext <;> simp [gEquiv]

lemma gBasis_one : gBasis 1 = (⟨0, 1⟩ : GaussianInt) := by
  rw [gBasis, Basis.coe_ofEquivFun]
  ext <;> simp [gEquiv]

lemma index_span (l : GaussianInt) (hl : l ≠ 0) :
    (AddMonoidHom.mulLeft l).range.index = Nr l := by
  have hinj : Function.Injective (AddMonoidHom.mulLeft l) := fun x y h => mul_left_cancel₀ hl h
  let eN : GaussianInt ≃ₗ[ℤ] (AddMonoidHom.mulLeft l).range :=
    (AddMonoidHom.ofInjective hinj).toIntLinearEquiv
  rw [AddSubgroup.index_eq_natAbs_det gBasis _ (gBasis.map eN)]
  have hcoe : ∀ i, ((gBasis.map eN) i : GaussianInt) = l * gBasis i := by
    intro i
    rw [Basis.map_apply]
    rfl
  simp only [hcoe]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, gBasis_repr, gBasis_zero, gBasis_one]
  simp [Nr, Zsqrtd.norm_def]

lemma card_quot (p : GaussianInt) (hp : p ≠ 0) :
    Nat.card (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) = Nr p := by
  rw [← Submodule.cardQuot_apply, Submodule.cardQuot, ← index_span p hp]
  congr 1
  ext x
  simp only [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_range, AddMonoidHom.coe_mulLeft,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩

lemma rank_projVandermonde_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (v w : Fin n → F) :
    (Matrix.projVandermonde v w).rank ≤ Fintype.card F + 1 := by
  classical
  let r : F → F → (Fin n → F) := fun a b c => a ^ (c : ℕ) * b ^ (c.rev : ℕ)
  let T : Finset (Fin n → F) := insert (r 1 0) (Finset.univ.image (fun t => r t 1))
  have hT : T.card ≤ Fintype.card F + 1 := by
    calc T.card ≤ (Finset.univ.image (fun t => r t 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fintype.card F + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
  have hrow : ∀ i, (Matrix.projVandermonde v w).row i ∈ Submodule.span F (T : Set (Fin n → F)) := by
    intro i
    have hri : (projVandermonde v w).row i = r (v i) (w i) := by
      ext c
      simp [projVandermonde, rectVandermonde, r, Matrix.row]
    rw [hri]
    by_cases hb : w i = 0
    · have : r (v i) (w i) = (v i) ^ (n - 1) • r 1 0 := by
        ext c
        simp only [r, hb, Pi.smul_apply, smul_eq_mul, one_pow, one_mul]
        by_cases hc : (c.rev : ℕ) = 0
        · have : (c : ℕ) = n - 1 := by
            have := Fin.val_rev c
            omega
          rw [hc, this]
        · rw [zero_pow hc, mul_zero, mul_zero]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    · have : r (v i) (w i) = (w i) ^ (n - 1) • r (v i / w i) 1 := by
        ext c
        simp only [r, Pi.smul_apply, smul_eq_mul, one_pow, mul_one, div_pow]
        have hcr : (c.rev : ℕ) + c = n - 1 := by
          have := Fin.val_rev c
          omega
        rw [← hcr, pow_add]
        field_simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  rw [Matrix.rank_eq_finrank_span_row]
  calc finrank F (Submodule.span F (Set.range (projVandermonde v w).row))
        ≤ finrank F (Submodule.span F (T : Set (Fin n → F))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hrow i
    _ ≤ T.card := finrank_span_finset_le_card T
    _ ≤ _ := hT

end P2M_91fec412

open P2M_91fec412

theorem solution (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (p : GaussianInt) (hp : Prime p)
    (U V : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) GaussianInt) (d : Fin (2 * k - 1) → GaussianInt)
    (hd : IsSmithNF (vandMatrix k S) U V d) :
    2 * (k : ℤ) - 2 - (Nr p : ℤ) ≤ (pdvdCount p d : ℤ) := by
  classical
  obtain ⟨hU, hV, hUAV, -⟩ := hd
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmax : (Ideal.span ({p} : Set GaussianInt)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  letI : Field (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) := Ideal.Quotient.field _
  have hcard := card_quot p hp0
  have hNr : Nr p ≠ 0 := by
    intro h
    apply hp0
    apply GaussianInt.norm_eq_zero.mp
    simpa [Nr] using h
  have : Finite (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNr)
  letI : Fintype (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) := Fintype.ofFinite _
  set π : GaussianInt →+* (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) :=
    Ideal.Quotient.mk _ with hπ
  have hmap : π.mapMatrix U * π.mapMatrix (vandMatrix k S) * π.mapMatrix V =
      Matrix.diagonal (fun i => π (d i)) := by
    have h := congrArg π.mapMatrix hUAV
    rw [map_mul, map_mul] at h
    rw [h, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero π)]
  have hUu : IsUnit (π.mapMatrix U).det := by
    rw [← RingHom.map_det]
    exact hU.map π
  have hVu : IsUnit (π.mapMatrix V).det := by
    rw [← RingHom.map_det]
    exact hV.map π
  have hrank : (π.mapMatrix (vandMatrix k S)).rank = Fintype.card {i // π (d i) ≠ 0} := by
    have h1 := Matrix.rank_diagonal (fun i => π (d i))
    rw [← hmap, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hVu,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUu] at h1
    convert h1
  have hvand : π.mapMatrix (vandMatrix k S) =
      Matrix.projVandermonde (fun j => π (S j).1) (fun j => π (S j).2) := by
    ext i j
    simp [vandMatrix, Matrix.projVandermonde, Matrix.rectVandermonde, RingHom.mapMatrix_apply]
  have hle := rank_projVandermonde_le (fun j => π (S j).1) (fun j => π (S j).2)
  rw [← hvand, hrank] at hle
  have hcardF : Fintype.card (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) = Nr p := by
    rw [← Nat.card_eq_fintype_card, hcard]
  rw [hcardF] at hle
  have h1 : ∀ i, π (d i) ≠ 0 ↔ ¬ p ∣ d i := by
    intro i
    rw [Ne, hπ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hc1 : pdvdCount p d = (Finset.univ.filter (fun i => p ∣ d i)).card := by
    unfold pdvdCount
    convert rfl
  have hc2 : Fintype.card {i // π (d i) ≠ 0} =
      (Finset.univ.filter (fun i => ¬ p ∣ d i)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 i
  have hsplit : (Finset.univ.filter (fun i => p ∣ d i)).card +
      (Finset.univ.filter (fun i => ¬ p ∣ d i)).card = 2 * k - 1 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  rw [hc2] at hle
  rw [hc1]
  omega
