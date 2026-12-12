-- Prove2me | solution 1 for IntervalOrderBalance.linear_sum_preserves_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:26:42.85629+00:00
-- url     : https://prove2.me/submissions/c1e9a16f-dd77-47f8-8a6f-2af930c11d6c

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (c e M : Nat) (hbal : e ≤ 3 * c) (hbal2 : 3 * c ≤ 2 * e) :
    e * M ≤ 3 * (c * M) ∧ 3 * (c * M) ≤ 2 * (e * M) := by
  constructor
  · have : 3 * (c * M) = (3 * c) * M := (Nat.mul_assoc 3 c M).symm
    rw [this]
    exact Nat.mul_le_mul_right M hbal
  · have h1 : 3 * (c * M) = (3 * c) * M := (Nat.mul_assoc 3 c M).symm
    have h2 : 2 * (e * M) = (2 * e) * M := (Nat.mul_assoc 2 e M).symm
    rw [h1, h2]
    exact Nat.mul_le_mul_right M hbal2
