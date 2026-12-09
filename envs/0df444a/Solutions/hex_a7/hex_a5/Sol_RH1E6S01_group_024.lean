-- Prove2me | solution 1 for RH1E6S01.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:19:43.111606+00:00
-- url     : https://prove2.me/submissions/8567a71a-3760-4344-8469-1927f629ba1b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b0.hex_dc.Thm_RH1E6S01_part_024_0
import Theorems.hex_67.hex_66.Thm_RH1E6S01_part_024_1
import Theorems.hex_0c.hex_48.Thm_RH1E6S01_part_024_2
import Theorems.hex_95.hex_a7.Thm_RH1E6S01_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_024 : RS5.BandZeros ((10821656518 : ℝ) / 65536) ((10862749128 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10821656518 : ℝ) / 65536) ((10862749128 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_024 <;> assumption
