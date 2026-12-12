-- Prove2me | solution 2 for IntervalOrderBalance.linear_sum_preserves_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:26:51.396821+00:00
-- url     : https://prove2.me/submissions/e207350f-bba9-45f6-aa23-e68a25dac1bc

import Mathlib.Tactic.Linarith

theorem solution (c e M : Nat) (hbal : e ≤ 3 * c) (hbal2 : 3 * c ≤ 2 * e) :
    e * M ≤ 3 * (c * M) ∧ 3 * (c * M) ≤ 2 * (e * M) := by
  constructor
  · calc e * M ≤ (3 * c) * M := Nat.mul_le_mul_right M hbal
      _ = 3 * (c * M) := by rw [Nat.mul_assoc]
  · calc 3 * (c * M) = (3 * c) * M := by rw [Nat.mul_assoc]
      _ ≤ (2 * e) * M := Nat.mul_le_mul_right M hbal2
      _ = 2 * (e * M) := by rw [Nat.mul_assoc]
