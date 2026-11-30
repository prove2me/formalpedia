-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sumset_size_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:20.358217+00:00
-- url     : https://prove2.me/submissions/4c8fa0dd-9988-4b89-b4cc-dbb0367c99e2

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ A B : Finset ℤ, ((A ×ˢ B).image (fun x => x.1 + x.2)).card ≤ A.card * B.card) ∧
      ∀ n : ℕ, ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
        ((A ×ˢ B).image (fun x => x.1 + x.2)).card = n ^ 2 := by
  refine ⟨fun A B => (Finset.card_image_le).trans (Finset.card_product A B).le, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, ∅, rfl, rfl, by simp⟩
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨(Finset.range n).image (fun a : ℕ => (a : ℤ)),
    (Finset.range n).image (fun b : ℕ => (n : ℤ) * b), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  · rw [Finset.card_image_of_injective _ (fun x y h => by
      have := mul_left_cancel₀ hn'.ne' h; exact_mod_cast this), Finset.card_range]
  · rw [Finset.card_image_of_injOn, Finset.card_product,
      Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_image_of_injective _ (fun x y h => by
        have := mul_left_cancel₀ hn'.ne' h; exact_mod_cast this), Finset.card_range, sq]
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio] at hx hy
    obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := hx
    obtain ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩ := hy
    simp only at hxy
    have hmod : ((a : ℤ) + n * b) % n = ((a' : ℤ) + n * b') % n := by rw [hxy]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha')] at hmod
    have hb2 : (n : ℤ) * b = n * b' := by linarith
    have := mul_left_cancel₀ hn'.ne' hb2
    simp only [Prod.mk.injEq]
    exact ⟨hmod, hb2⟩
