-- Prove2me | solution 2 for YM202.thm4_wv16_beats_1link_su4_hk
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:23:16.243577+00:00
-- url     : https://prove2.me/submissions/839ac57d-2466-47d8-ac26-09d1f7646848

import Theorems.hex_b8.hex_6e.Thm_YM202_add_le_add_right_z
import Theorems.hex_4a.hex_bf.Thm_YM202_add_le_add_z
import Theorems.hex_8c.hex_57.Thm_YM202_le_add_right_z
import Theorems.hex_60.hex_8e.Thm_YM202_le_refl_z
import Theorems.hex_2a.hex_f0.Thm_YM202_le_trans_z
import Theorems.hex_a0.hex_1e.Thm_YM202_lt_of_add_witness
import Theorems.hex_91.hex_98.Thm_YM202_mul_le_mul_right_z

open YM202

theorem solution :
    10000 < 8 * 243 + 112 * 88 ∧
    (8 * 243 * 1000 + 28 * (2000 + 1146) * 88) < 10000 * 1000 := by
  constructor
  · exact lt_of_add_witness _ _ 1799 rfl
  · -- LHS = 1944000 + 7751744 = 9695744 < 10000000
    -- Prove via 9696 < 10000 (witness 303) * 1000
    have h1 : 8 * 243 * 1000 + 28 * (2000 + 1146) * 88 <= 9696 * 1000 := le_add_right_z _ 256
    have h2 : 9696 < 10000 := lt_of_add_witness _ _ 303 rfl
    have h3 : 9696 * 1000 + 1 <= 10000 * 1000 := by
      have hm : 9697 * 1000 <= 10000 * 1000 := mul_le_mul_right_z h2 1000
      have hs : 9696 * 1000 + 1 <= 9696 * 1000 + 1000 :=
        add_le_add_z (le_refl_z _) (le_add_right_z 1 999)
      exact le_trans_z hs hm
    exact le_trans_z (add_le_add_right_z h1 1) h3
