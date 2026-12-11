-- Prove2me | solution 1 for YM190.mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:51:54.552818+00:00
-- url     : https://prove2.me/submissions/2db6985a-a973-412d-a29f-33a77e47cfb7

import Theorems.hex_e9.hex_db.Thm_YM190_le_add_right_c
import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c

open YM190

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact le_trans_c ih (le_add_right_c _ c)
