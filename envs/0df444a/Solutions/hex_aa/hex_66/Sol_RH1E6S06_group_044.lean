-- Prove2me | solution 1 for RH1E6S06.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:15:49.243149+00:00
-- url     : https://prove2.me/submissions/8274b0af-d336-4104-86a6-c11c2a03c87e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_60.hex_40.Thm_RH1E6S06_part_044_0
import Theorems.hex_ad.hex_3a.Thm_RH1E6S06_part_044_1
import Theorems.hex_33.hex_27.Thm_RH1E6S06_part_044_2
import Theorems.hex_45.hex_30.Thm_RH1E6S06_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_044 : RS5.BandZeros ((27873920868 : ℝ) / 65536) ((27911528221 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27873920868 : ℝ) / 65536) ((27911528221 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_044 <;> assumption
