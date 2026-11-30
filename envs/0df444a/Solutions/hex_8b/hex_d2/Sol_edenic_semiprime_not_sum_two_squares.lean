-- Prove2me | solution 1 for edenic_semiprime_not_sum_two_squares
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-25T07:29:11.63218+00:00
-- url     : https://prove2.me/submissions/0313b013-103f-426e-9049-8c869faa6ca6

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Theorems.hex_bf.hex_fb.Thm_edenic_semiprime_mod_four

theorem solution (n : ℕ) (h : IsEdenicSemiprime n) :
    ¬∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have h4 : n % 4 = 3 := edenic_semiprime_mod_four n h
  rintro ⟨a, b, rfl⟩
  rw [Nat.add_mod] at h4
  have hsq : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
    rw [Nat.pow_mod]
    have trich : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases trich with h | h | h | h <;> rw [h] <;> decide
  rcases hsq a with ha0 | ha1
  · rcases hsq b with hb0 | hb1
    · rw [ha0, hb0] at h4
      exact absurd h4 (by decide)
    · rw [ha0, hb1] at h4
      exact absurd h4 (by decide)
  · rcases hsq b with hb0 | hb1
    · rw [ha1, hb0] at h4
      exact absurd h4 (by decide)
    · rw [ha1, hb1] at h4
      exact absurd h4 (by decide)
