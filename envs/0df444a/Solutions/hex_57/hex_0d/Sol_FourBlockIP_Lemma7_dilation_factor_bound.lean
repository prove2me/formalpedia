-- Prove2me | solution 1 for FourBlockIP.Lemma7.dilation_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:31.994423+00:00
-- url     : https://prove2.me/submissions/bbede785-70ba-49f1-9600-b9b8153274f9

import Mathlib

theorem solution (p M : ℕ) :
    (2 * max p 1 * M) ^ p ≤ M ^ p * 2 ^ (p * (Nat.log 2 (max p 1) + 2)) := by
  have h1 : max p 1 < 2 ^ (Nat.log 2 (max p 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 * max p 1 ≤ 2 ^ (Nat.log 2 (max p 1) + 2) := by
    rw [pow_succ]; omega
  calc (2 * max p 1 * M) ^ p = (2 * max p 1) ^ p * M ^ p := by rw [mul_pow]
    _ ≤ (2 ^ (Nat.log 2 (max p 1) + 2)) ^ p * M ^ p :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 p)
    _ = M ^ p * 2 ^ (p * (Nat.log 2 (max p 1) + 2)) := by rw [← pow_mul, mul_comm (Nat.log 2 _ + 2), mul_comm]
