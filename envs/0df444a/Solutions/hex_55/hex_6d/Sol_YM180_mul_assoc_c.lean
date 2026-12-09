-- Prove2me | solution 1 for YM180.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:38:32.048258+00:00
-- url     : https://prove2.me/submissions/a5430238-6dc5-4dbd-a611-cc64582a1550

import Theorems.hex_15.hex_75.Thm_YM180_add_mul_c

open YM180

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    change (0 * b) * c = 0 * (b * c)
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul k b, add_mul_c (k * b) b c, ih, Nat.succ_mul k (b * c)]
