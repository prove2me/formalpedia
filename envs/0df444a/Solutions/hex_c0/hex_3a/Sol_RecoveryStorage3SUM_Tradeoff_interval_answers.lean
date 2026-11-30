-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.interval_answers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:38.463785+00:00
-- url     : https://prove2.me/submissions/ec5a5144-6925-4efd-8312-07e2a72f50d6

import Mathlib

set_option autoImplicit false

theorem solution (J : ℕ) (z g : Fin J → ℤ) (count : ℤ) (hcount : 0 ≤ count)
    (h : ∀ j, 0 ≤ z j - count ∧ z j - count ≤ g j) :
    (∀ j, z j - g j ≤ count ∧ count ≤ z j) ∧
      ((∃ j, 0 < z j - g j) → 0 < count) ∧
      ((∃ j, z j ≤ 0) → count = 0) ∧
      (∀ j, g j = 0 → z j = count) := by
  refine ⟨fun j => ⟨by linarith [(h j).2], by linarith [(h j).1]⟩, ?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩; linarith [(h j).2]
  · rintro ⟨j, hj⟩; linarith [(h j).1]
  · intro j hj; have := h j; rw [hj] at this; linarith [this.1, this.2]
