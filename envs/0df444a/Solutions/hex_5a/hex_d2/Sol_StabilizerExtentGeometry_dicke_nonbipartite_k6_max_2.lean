-- Prove2me | solution 2 for StabilizerExtentGeometry.dicke_nonbipartite_k6_max
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:06:37.155308+00:00
-- url     : https://prove2.me/submissions/ab819d7c-8125-4fdf-a96b-09d20e146dd7

import Mathlib.Tactic

theorem solution :
    ∀ v : Nat, 3 ≤ v → 8 * (v * (v - 1)) * (v * (v - 1)) ≤ 225 * 2 ^ (v - 1) := by
  intro v hv
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := ⟨v - 3, by omega⟩
  have key : ∀ k : ℕ, 8 * ((k + 3) * (k + 2)) * ((k + 3) * (k + 2)) ≤ 225 * 2 ^ (k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      by_cases h : n < 8
      · interval_cases n <;> norm_num
      · rw [pow_succ]
        have h8 : 8 ≤ n := by omega
        nlinarith [ih, Nat.mul_le_mul h8 h8, sq_nonneg n, Nat.zero_le (n*n*n), Nat.zero_le (n*n*n*n)]
  have := key k
  simpa [show k + 3 - 1 = k + 2 by omega] using this
