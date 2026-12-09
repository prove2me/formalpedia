-- Prove2me | solution 1 for RH1E6S04.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:50:41.775014+00:00
-- url     : https://prove2.me/submissions/df7421b6-8f11-4f8f-bf14-736e0852921f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_34.hex_bb.Thm_RH1E6S04_part_008_0
import Theorems.hex_ca.hex_d4.Thm_RH1E6S04_part_008_1
import Theorems.hex_d4.hex_e6.Thm_RH1E6S04_part_008_2
import Theorems.hex_7c.hex_90.Thm_RH1E6S04_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_008 : RS5.BandZeros ((19971237742 : ℝ) / 65536) ((20010009912 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19971237742 : ℝ) / 65536) ((20010009912 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_008 <;> assumption
