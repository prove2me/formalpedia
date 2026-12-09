-- Prove2me | solution 1 for RH1E6S10.group_067
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:10:07.152402+00:00
-- url     : https://prove2.me/submissions/c54076d0-134e-4ad1-8495-adf729d899cc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2a.hex_23.Thm_RH1E6S10_part_067_0
import Theorems.hex_ba.hex_65.Thm_RH1E6S10_part_067_1
import Theorems.hex_58.hex_0a.Thm_RH1E6S10_part_067_2
import Theorems.hex_62.hex_fd.Thm_RH1E6S10_part_067_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_067 : RS5.BandZeros ((41759638238 : ℝ) / 65536) ((41795931181 : ℝ) / 65536) 1016 := by
  have g0 := part_067_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_067_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_067_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_067_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41759638238 : ℝ) / 65536) ((41795931181 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_067 <;> assumption
