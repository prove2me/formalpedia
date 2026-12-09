-- Prove2me | solution 1 for RH1E6S10.group_060
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:50:29.435807+00:00
-- url     : https://prove2.me/submissions/db4e12b6-4e73-4745-b6c8-a518c41d10e8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_be.hex_71.Thm_RH1E6S10_part_060_0
import Theorems.hex_99.hex_84.Thm_RH1E6S10_part_060_1
import Theorems.hex_b2.hex_29.Thm_RH1E6S10_part_060_2
import Theorems.hex_6b.hex_af.Thm_RH1E6S10_part_060_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_060 : RS5.BandZeros ((41505510838 : ℝ) / 65536) ((41541823001 : ℝ) / 65536) 1016 := by
  have g0 := part_060_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_060_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_060_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_060_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41505510838 : ℝ) / 65536) ((41541823001 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_060 <;> assumption
