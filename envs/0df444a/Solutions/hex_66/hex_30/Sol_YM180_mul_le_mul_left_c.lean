-- Prove2me | solution 1 for YM180.mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:40:19.251723+00:00
-- url     : https://prove2.me/submissions/7076003a-d39e-43e3-bc2b-4bc1b814ef55

import Theorems.hex_30.hex_96.Thm_YM180_add_le_add_left_c
import Theorems.hex_25.hex_7e.Thm_YM180_add_le_add_right_c

open YM180

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul k a, Nat.succ_mul k b]
    exact Nat.le_trans (add_le_add_right_c ih a) (add_le_add_left_c h (k * b))
