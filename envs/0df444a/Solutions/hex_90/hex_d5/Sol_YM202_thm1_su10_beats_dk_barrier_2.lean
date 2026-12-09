-- Prove2me | solution 2 for YM202.thm1_su10_beats_dk_barrier
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:22:26.133094+00:00
-- url     : https://prove2.me/submissions/00b9bb46-6716-49e6-af61-11c65c7183a8

import Theorems.hex_8c.hex_57.Thm_YM202_le_add_right_z
import Theorems.hex_2a.hex_f0.Thm_YM202_le_trans_z
import Theorems.hex_a0.hex_1e.Thm_YM202_lt_of_add_witness
import Theorems.hex_0c.hex_05.Thm_YM202_mul_le_mul_left_z

open YM202

theorem solution : 4000 * 2500 < 407 * 24649 := by
  -- Step 1: 4000 * 2500 = 10000000 < 407 * 24571 = 10000397 (witness 396)
  have h1 : 4000 * 2500 < 407 * 24571 := lt_of_add_witness _ _ 396 rfl
  -- Step 2: 24571 <= 24649 (witness 78) => 407 * 24571 <= 407 * 24649
  have h2 : 24571 <= 24649 := le_add_right_z 24571 78
  have h3 : 407 * 24571 <= 407 * 24649 := mul_le_mul_left_z 407 h2
  exact le_trans_z h1 h3
