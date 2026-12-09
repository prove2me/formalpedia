-- Prove2me | solution 1 for RH1E6S04.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:05:34.493414+00:00
-- url     : https://prove2.me/submissions/79e628c7-010a-421d-9521-15af9c5ad816

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_34.hex_9c.Thm_RH1E6S04_part_015_0
import Theorems.hex_0e.hex_be.Thm_RH1E6S04_part_015_1
import Theorems.hex_ef.hex_32.Thm_RH1E6S04_part_015_2
import Theorems.hex_dd.hex_35.Thm_RH1E6S04_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_015 : RS5.BandZeros ((20242497358 : ℝ) / 65536) ((20281221162 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20242497358 : ℝ) / 65536) ((20281221162 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_015 <;> assumption
