-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_strictly_above_mana_all_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:02:28.242764+00:00
-- url     : https://prove2.me/submissions/51583fe7-ba74-4695-913a-d473df19384c

import Mathlib.Tactic

theorem solution :
    ∀ n : Nat, 1 ≤ n → 5 ^ n < 3 ^ n * (3 ^ (n / 2) * 2 ^ (n % 2)) := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
  have h1 : (2 * q + r) / 2 = q := by omega
  have h2 : (2 * q + r) % 2 = r := by omega
  rw [h1, h2]
  have e1 : 5 ^ (2 * q + r) = 25 ^ q * 5 ^ r := by rw [pow_add, pow_mul]; norm_num
  have e2 : 3 ^ (2 * q + r) * (3 ^ q * 2 ^ r) = 27 ^ q * (3 ^ r * 2 ^ r) := by
    rw [pow_add, pow_mul]
    have : (27:ℕ) ^ q = 9 ^ q * 3 ^ q := by rw [← mul_pow]; norm_num
    rw [this]; ring
  rw [e1, e2]
  have hle : 25 ^ q ≤ 27 ^ q := Nat.pow_le_pow_left (by norm_num) q
  have hpos : 0 < 27 ^ q := by positivity
  interval_cases r
  · have hlt : 25 ^ q < 27 ^ q := Nat.pow_lt_pow_left (by norm_num) (by omega)
    simpa using hlt
  · simp; nlinarith
