-- Prove2me | solution 1 for Sublemma.MO.mo_225699
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:14.244693+00:00
-- url     : https://prove2.me/submissions/36f97001-8a0a-4ef6-bfa1-5fe8c3e8fd55

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    (2 ≤ 3 ∧ ((3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p ∧ ((-3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p) ∧
    (2 ≤ p - 3 ∧ (3 * 2 ^ ((p - 3) / 2) : ℤ) ^ 2 = 2 ^ p + 2 ^ (p - 3) * 1 ^ p) := by
  intro p hp h7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨s, hs⟩ := hodd
  have e1 : (p - 3) / 2 = s - 1 := by omega
  have e2 : p - 3 = 2 * (s - 1) := by omega
  have hs1 : 1 ≤ s := by omega
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by omega, ?_⟩
  rw [e1, e2, hs]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_pow, mul_one]
  have : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
  rw [this]
  ring
