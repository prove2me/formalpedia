-- Prove2me | solution 1 for YM190.mul_pos_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:53:23.66076+00:00
-- url     : https://prove2.me/submissions/931ce85b-43de-4153-83c8-f357075a131d

import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c
import Theorems.hex_9f.hex_63.Thm_YM190_mul_le_mul_left_c
import Theorems.hex_3f.hex_50.Thm_YM190_mul_one_c

open YM190

theorem solution {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h1 : a * 1 ≤ a * b := mul_le_mul_left_c a hb
  rw [mul_one_c] at h1
  exact le_trans_c ha h1
