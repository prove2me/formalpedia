-- Prove2me | solution 1 for GlobalTheory.AmpleFiniteOrder.exists_ge_cast_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:34:29.604634+00:00
-- url     : https://prove2.me/submissions/096a4a76-824f-44c9-95c0-96122f6f592a

import Mathlib

theorem solution (K : Type) [Field K] (t : ℕ) : ∃ n : ℕ, t ≤ n ∧ (n : K) ≠ 0 := by
  by_cases h : ringChar K = 0
  · refine ⟨t + 1, by omega, ?_⟩
    have : CharZero K := by
      have : CharP K 0 := by rw [← h]; exact ringChar.charP K
      exact CharP.charP_to_charZero K
    exact_mod_cast Nat.succ_ne_zero t
  · refine ⟨t * ringChar K + 1, ?_, ?_⟩
    · have := Nat.pos_of_ne_zero h
      nlinarith
    · have : ((ringChar K : ℕ) : K) = 0 := ringChar.Nat.cast_ringChar
      push_cast
      rw [this]; simp
