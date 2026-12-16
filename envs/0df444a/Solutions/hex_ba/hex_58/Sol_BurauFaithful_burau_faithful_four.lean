-- Prove2me | solution 1 for BurauFaithful.burau_faithful_four
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T19:43:33.323486+00:00
-- url     : https://prove2.me/submissions/7565c31e-fac2-418f-bcea-594e682568d4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Theorems.hex_f5.hex_36.Thm_BurauFaithful_burau_faithful_on_brun4

set_option autoImplicit false

open LaurentPolynomial BraidsLinksMCG BurauFaithful

private lemma burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    burauRep n (sigma i) = burauGen i :=
  PresentedGroup.toGroup.of _

private lemma burauGen_val {n : ℕ} (i : Fin (n - 1)) :
    ((burauGen i : GL (Fin n) (LaurentPolynomial ℤ)) : Matrix (Fin n) (Fin n) _) = burauMatrix i :=
  rfl

/-- The Burau matrices of `σ₁σ₂` and `σ₂σ₁` differ in entry `(0, 2)`: it is `t²` for the
first product and `0` for the second. -/
private lemma burau4_sigma_noncomm :
    burauRep 4 (sigma (0 : Fin 3) * sigma (1 : Fin 3)) ≠
      burauRep 4 (sigma (1 : Fin 3) * sigma (0 : Fin 3)) := by
  intro h
  rw [map_mul, map_mul, burauRep_sigma, burauRep_sigma] at h
  have h02 := congrArg (fun g : GL (Fin 4) (LaurentPolynomial ℤ) =>
    (g.val : Matrix (Fin 4) (Fin 4) (LaurentPolynomial ℤ)) 0 2) h
  simp only [Units.val_mul, burauGen_val, Matrix.mul_apply, Fin.sum_univ_four,
    burauMatrix_apply] at h02
  norm_num at h02
  have hT : (T 1 : LaurentPolynomial ℤ) * T 1 ≠ 0 :=
    ((isUnit_T 1).mul (isUnit_T 1)).ne_zero
  exact hT (by simpa using h02)

private lemma braid4_noncomm :
    sigma (0 : Fin 3) * sigma (1 : Fin 3) ≠ (sigma (1 : Fin 3) * sigma (0 : Fin 3) : ArtinBraidGroup 4) :=
  fun h => burau4_sigma_noncomm (congrArg (burauRep 4) h)

theorem solution : Function.Injective (burauRep 4) := by
  have hnoncentral : ¬ (⊤ : Subgroup (ArtinBraidGroup 4)) ≤ Subgroup.center (ArtinBraidGroup 4) := by
    intro hc
    have hz : sigma (0 : Fin 3) ∈ Subgroup.center (ArtinBraidGroup 4) := hc (Subgroup.mem_top _)
    exact braid4_noncomm ((Subgroup.mem_center_iff.mp hz (sigma (1 : Fin 3))).symm)
  have hnontrivial : (⊤ : Subgroup (ArtinBraidGroup 4)) ≠ ⊥ := by
    intro hb
    apply hnoncentral
    rw [hb]
    exact bot_le
  have hker := burau_faithful_on_brun4 ⊤ hnontrivial hnoncentral
  rw [injective_iff_map_eq_one]
  exact fun x hx => hker x (Subgroup.mem_top x) hx
