-- Prove2me | solution 1 for RH1E6S12.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:28:39.088418+00:00
-- url     : https://prove2.me/submissions/fc7cca50-2a30-4e40-9209-8242c8be8577

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c7.hex_3c.Thm_RH1E6S12_part_018_0
import Theorems.hex_18.hex_6b.Thm_RH1E6S12_part_018_1
import Theorems.hex_42.hex_84.Thm_RH1E6S12_part_018_2
import Theorems.hex_f9.hex_83.Thm_RH1E6S12_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_018 : RS5.BandZeros ((46522848094 : ℝ) / 65536) ((46558804274 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46522848094 : ℝ) / 65536) ((46558804274 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_018 <;> assumption
