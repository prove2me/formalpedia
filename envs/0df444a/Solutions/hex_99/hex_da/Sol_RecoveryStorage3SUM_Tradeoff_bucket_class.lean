-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bucket_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:20:23.772682+00:00
-- url     : https://prove2.me/submissions/855540a4-1cc3-43f8-98fe-7bf0a0331409

import Mathlib

set_option autoImplicit false

theorem solution (B : Finset ℤ) (p a r : ℤ) (hr0 : 0 ≤ r) (hrp : r < p) :
    B.filter (fun b => (a + b) % p = r) = B.filter (fun b => b % p = (r - a) % p) := by
  ext b
  simp only [Finset.mem_filter]
  have hr : r % p = r := Int.emod_eq_of_lt hr0 hrp
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    have h1 : (a + b) ≡ r [ZMOD p] := by unfold Int.ModEq; rw [h, hr]
    have h2 : b ≡ r - a [ZMOD p] := by
      have h3 : a + b ≡ a + (r - a) [ZMOD p] := by rwa [show a + (r - a) = r by ring]
      exact Int.ModEq.add_left_cancel' a h3
    exact h2
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    have h2 : b ≡ r - a [ZMOD p] := h
    have h1 : a + b ≡ a + (r - a) [ZMOD p] := h2.add_left a
    rw [show a + (r - a) = r by ring] at h1
    unfold Int.ModEq at h1
    rw [h1, hr]
