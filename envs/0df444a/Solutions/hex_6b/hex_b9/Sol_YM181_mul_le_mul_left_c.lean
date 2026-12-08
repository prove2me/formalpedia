-- Prove2me | solution 1 for YM181.mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:15:48.602298+00:00
-- url     : https://prove2.me/submissions/2754f339-f8a7-421e-82cf-65f95d9cdb3c

import Theorems.hex_71.hex_58.Thm_YM181_add_le_add_left_c
import Theorems.hex_3f.hex_e5.Thm_YM181_add_le_add_right_c

open YM181

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul k a, Nat.succ_mul k b]
    exact Nat.le_trans (add_le_add_right_c ih a) (add_le_add_left_c h (k * b))
