-- Prove2me | solution 1 for ModPHammingCapacity.exact_p3_permanent_separation_inequality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:37:45.25819+00:00
-- url     : https://prove2.me/submissions/48e9acf5-3547-4f0b-9602-f39e2e72ccca

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    ∀ n : Nat, 50 ≤ n →
      3 ^ n * (1 + n + n * (n - 1) / 2) ^ 2 < 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have e1 : (p + 1 + 1) * (p + 1 + 1 - 1) / 2 = (p + 1) * (p + 1 - 1) / 2 + (p + 1) := by
      have h : (p + 1 + 1) * (p + 1 + 1 - 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [h, Nat.add_mul_div_left _ _ (by decide)]
    have e2 : 24 * (p + 1) ≤ (p + 1) * (p + 1 - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simp only [Nat.add_sub_cancel]
      nlinarith
    rw [e1]
    generalize (p + 1) * (p + 1 - 1) / 2 = m at e2 ih ⊢
    have key : 3 * (1 + (p + 1 + 1) + (m + (p + 1))) ^ 2 ≤ 4 * (1 + (p + 1) + m) ^ 2 := by
      nlinarith
    calc 3 ^ (p + 1 + 1) * (1 + (p + 1 + 1) + (m + (p + 1))) ^ 2
        = 3 ^ (p + 1) * (3 * (1 + (p + 1 + 1) + (m + (p + 1))) ^ 2) := by ring
      _ ≤ 3 ^ (p + 1) * (4 * (1 + (p + 1) + m) ^ 2) := Nat.mul_le_mul_left _ key
      _ = 4 * (3 ^ (p + 1) * (1 + (p + 1) + m) ^ 2) := by ring
      _ < 4 * 4 ^ (p + 1) := by omega
      _ = 4 ^ (p + 1 + 1) := by ring
