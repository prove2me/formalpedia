-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.expansion_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:50.209866+00:00
-- url     : https://prove2.me/submissions/82b3a44d-3879-4339-81ca-61b22fa8aff6

import Mathlib
set_option autoImplicit false
theorem solution (A B Ahat Cs : Finset ℤ) (p r : ℤ) (hr0 : 0 ≤ r) (hrp : r < p)
    (hAA : Ahat ⊆ A)
    (hcov : ∀ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cs), x.1 ∈ Ahat) :
    (Ahat ×ˢ B).filter (fun x => x.2 % p = (r - x.1) % p ∧ x.1 + x.2 ∉ Cs) =
      (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cs) := by
  have hr : r % p = r := Int.emod_eq_of_lt hr0 hrp
  have key : ∀ a b : ℤ, (a + b) % p = r ↔ b % p = (r - a) % p := by
    intro a b
    constructor
    · intro h
      have h1 : a + b ≡ a + (r - a) [ZMOD p] := by
        unfold Int.ModEq; rw [h, show a + (r - a) = r by ring, hr]
      exact Int.ModEq.add_left_cancel' a h1
    · intro h
      have h2 : b ≡ r - a [ZMOD p] := h
      have h1 : a + b ≡ a + (r - a) [ZMOD p] := h2.add_left a
      rw [show a + (r - a) = r by ring] at h1
      unfold Int.ModEq at h1
      rw [h1, hr]
  ext x
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha, hb⟩, hm, hu⟩
    exact ⟨⟨hAA ha, hb⟩, (key x.1 x.2).mpr hm, hu⟩
  · rintro ⟨⟨ha, hb⟩, hm, hu⟩
    have hx : x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cs) := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, hm, hu⟩
    exact ⟨⟨hcov x hx, hb⟩, (key x.1 x.2).mp hm, hu⟩
