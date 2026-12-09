-- Prove2me | solution 1 for RH1E6S05.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:44:29.115781+00:00
-- url     : https://prove2.me/submissions/769cf77e-35a4-4aac-a84f-37e9ba37364e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_26.hex_4e.Thm_RH1E6S05_part_053_0
import Theorems.hex_d8.hex_3a.Thm_RH1E6S05_part_053_1
import Theorems.hex_10.hex_a2.Thm_RH1E6S05_part_053_2
import Theorems.hex_1d.hex_35.Thm_RH1E6S05_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_053 : RS5.BandZeros ((24958748114 : ℝ) / 65536) ((24996736175 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24958748114 : ℝ) / 65536) ((24996736175 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_053 <;> assumption
