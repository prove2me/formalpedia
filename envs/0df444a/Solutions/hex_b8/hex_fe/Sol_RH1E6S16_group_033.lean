-- Prove2me | solution 1 for RH1E6S16.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:12:26.613082+00:00
-- url     : https://prove2.me/submissions/ae03df87-24ec-426c-b33e-bfe32bf32387

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_47.hex_69.Thm_RH1E6S16_part_033_0
import Theorems.hex_72.hex_4c.Thm_RH1E6S16_part_033_1
import Theorems.hex_29.hex_c9.Thm_RH1E6S16_part_033_2
import Theorems.hex_0f.hex_de.Thm_RH1E6S16_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_033 : RS5.BandZeros ((60144301290 : ℝ) / 65536) ((60179495385 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60144301290 : ℝ) / 65536) ((60179495385 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_033 <;> assumption
