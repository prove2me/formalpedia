-- Prove2me | solution 2 for YM190.universal_star_incidence_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:54:35.13637+00:00
-- url     : https://prove2.me/submissions/89b656e9-824d-4b99-b6b3-4797711ecbd3

import Theorems.hex_e9.hex_db.Thm_YM190_le_add_right_c
import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c
import Theorems.hex_5f.hex_6a.Thm_YM190_mul_assoc_c
import Theorems.hex_71.hex_b7.Thm_YM190_mul_comm_c
import Theorems.hex_9f.hex_63.Thm_YM190_mul_le_mul_left_c
import Theorems.hex_2c.hex_15.Thm_YM190_sub_le_c
import Theorems.hex_82.hex_6c.Thm_YM190_sub_le_sub_left_c

open YM190

theorem solution (k h : Nat) (hk : 1 ≤ k) :
    k * (16 - 2 * k - h) ≤ 7 * (2 * k + h) := by
  have h2k : 2 ≤ 2 * k := mul_le_mul_left_c 2 hk
  have ha : 16 - 2 * k ≤ 14 := sub_le_sub_left_c 16 h2k
  have h1 : 16 - 2 * k - h ≤ 14 := le_trans_c (sub_le_c (16 - 2 * k) h) ha
  have h2 : k * (16 - 2 * k - h) ≤ k * 14 := mul_le_mul_left_c k h1
  have h3 : k * 14 = 7 * (2 * k) := by
    rw [mul_comm_c k 14, ← mul_assoc_c 7 2 k]
  have h4 : 7 * (2 * k) ≤ 7 * (2 * k + h) := mul_le_mul_left_c 7 (le_add_right_c (2 * k) h)
  exact le_trans_c h2 (h3 ▸ h4)
