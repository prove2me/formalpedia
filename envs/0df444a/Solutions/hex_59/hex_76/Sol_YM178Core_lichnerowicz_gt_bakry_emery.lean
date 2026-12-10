-- Prove2me | solution 1 for YM178Core.lichnerowicz_gt_bakry_emery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:34:55.070016+00:00
-- url     : https://prove2.me/submissions/7374c151-1819-4085-aadb-7924c8120008

import Theorems.hex_e1.hex_00.Thm_YM178Core_sub_two_lt_sub_one

open YM178Core

theorem solution (k : Nat) :
    (k + 2) * ((k + 2) * (k + 2) - 2) < (k + 2) * ((k + 2) * (k + 2) - 1) := by
  have h1 : 2 ≤ k + 2 := Nat.le_add_left 2 k
  have h4 : 4 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul h1 h1
  have h2 : 2 ≤ (k + 2) * (k + 2) := Nat.le_trans (by decide : 2 ≤ 4) h4
  exact Nat.mul_lt_mul_of_pos_left (sub_two_lt_sub_one ((k + 2) * (k + 2)) h2) (Nat.succ_pos (k + 1))
