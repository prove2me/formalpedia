-- Prove2me | solution 1 for RH1E6S15.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:30:54.910696+00:00
-- url     : https://prove2.me/submissions/bf6f75d3-8487-44ec-ae27-770d1ad0ac1b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c1.hex_5e.Thm_RH1E6S15_part_008_0
import Theorems.hex_70.hex_31.Thm_RH1E6S15_part_008_1
import Theorems.hex_1c.hex_56.Thm_RH1E6S15_part_008_2
import Theorems.hex_70.hex_df.Thm_RH1E6S15_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_008 : RS5.BandZeros ((55988782582 : ℝ) / 65536) ((56024171664 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((55988782582 : ℝ) / 65536) ((56024171664 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_008 <;> assumption
