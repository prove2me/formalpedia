-- Prove2me | solution 1 for QMAQCMASpecForr.claim_13_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:08.526962+00:00
-- url     : https://prove2.me/submissions/34908f86-538d-456a-9bcb-1d202f340a22

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

open QMAQCMASpecForr

private lemma small_support {n ℓ R : ℕ} {o : ℝ} {u : Fock n ℓ} (hu : IsQEC R o u) :
    ∃ S : Finset (Cube n), S.card ≤ R + 1 ∧ ∀ z, 0 < occ u z → z ∈ S := by
  let U := Finset.univ.erase (zeroC n)
  let T := U.filter fun z => 0 < occ u z
  have hsum : (∑ z ∈ U, occ u z) + occ u (zeroC n) = ℓ := by
    unfold U
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact u.property
  have hℓ : ℓ ≤ occ u (zeroC n) + R := by
    exact_mod_cast (sub_le_iff_le_add.mp hu.1)
  have hT : T.card ≤ R := by
    calc
      T.card = ∑ _z ∈ T, 1 := by simp
      _ ≤ ∑ z ∈ T, occ u z :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z ∈ U, occ u z :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ R := by omega
  refine ⟨insert (zeroC n) T, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hT 1), ?_⟩
  intro z hz
  by_cases h : z = zeroC n
  · exact Finset.mem_insert.mpr (.inl h)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, hz⟩))

theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (o : ℝ) (u : Fock n ℓ)
    (hu : IsQEC R o u) (y : Cube n) (hy : y ≠ zeroC n) :
    ((diff2 y (fun x => occ u x)).ncard : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨S, hcard, hS⟩ := small_support hu
  have hinv (x : Cube n) : xorC (xorC x y) y = x := by
    funext i
    simp only [xorC]
    cases x i <;> cases y i <;> rfl
  have hne (x : Cube n) : xorC x y ≠ x := by
    intro h
    apply hy
    funext i
    have hi := congrFun h i
    simp only [xorC, zeroC] at hi ⊢
    revert hi
    cases x i <;> cases y i <;> decide
  let f (p : Cube n × Cube n) (z : Cube n) :=
    ((occ u z : ℤ) - deltaY y (xorC p.1 y) (xorC p.2 y) z).toNat
  have hsub : diff2 y (fun x => occ u x) ⊆
      ((S ×ˢ S).image f : Set (Cube n → ℕ)) := by
    rintro v ⟨x, x', hxx', hcross, hv⟩
    have hcross' : xorC x y ≠ x' := by
      intro h
      exact hcross (by rw [← h, hinv])
    have hdiff : xorC x y ≠ xorC x' y := by
      intro h
      apply hxx'
      rw [← hinv x, h, hinv]
    have ha : 0 < occ u (xorC x y) := by
      have h := hv (xorC x y)
      simp [deltaY, hdiff, hne x, hcross'] at h
      omega
    have hb : 0 < occ u (xorC x' y) := by
      have h := hv (xorC x' y)
      simp [deltaY, hdiff.symm, hcross.symm, hne x'] at h
      omega
    refine Finset.mem_image.mpr ⟨(xorC x y, xorC x' y),
      Finset.mem_product.mpr ⟨hS _ ha, hS _ hb⟩, ?_⟩
    funext z
    simp only [f, hinv, hv z, add_sub_cancel_right, Int.toNat_natCast]
  have hbound : (diff2 y (fun x => occ u x)).ncard ≤ (R + 1) ^ 2 := by
    calc
      _ ≤ ((S ×ˢ S).image f : Set (Cube n → ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((S ×ˢ S).image f).card := Set.ncard_coe_finset _
      _ ≤ (S ×ˢ S).card := Finset.card_image_le
      _ ≤ (R + 1) ^ 2 := by
        rw [Finset.card_product, pow_two]
        exact Nat.mul_le_mul hcard hcard
  exact_mod_cast hbound
