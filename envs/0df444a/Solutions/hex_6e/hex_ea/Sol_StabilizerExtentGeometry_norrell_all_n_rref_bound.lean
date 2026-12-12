-- Prove2me | solution 1 for StabilizerExtentGeometry.norrell_all_n_rref_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:04:14.842969+00:00
-- url     : https://prove2.me/submissions/761fddd2-9b76-4bf1-a6f7-b0b6a67f0963

import Mathlib.Tactic

theorem solution (n k : Nat) (hk : k ≤ n) :
    4 ^ k * 3 ^ (n - k) ≤ 4 ^ n := by
  calc 4 ^ k * 3 ^ (n - k) ≤ 4 ^ k * 4 ^ (n - k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4 ^ n := by rw [← pow_add]; congr 1; omega
