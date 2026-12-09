-- Prove2me | solution 1 for RH1E6S07.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:16:14.77443+00:00
-- url     : https://prove2.me/submissions/d81a2657-3fe7-4037-9929-f90c7be63ff9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0c.hex_62.Thm_RH1E6S07_part_046_0
import Theorems.hex_28.hex_66.Thm_RH1E6S07_part_046_1
import Theorems.hex_7f.hex_ce.Thm_RH1E6S07_part_046_2
import Theorems.hex_22.hex_87.Thm_RH1E6S07_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_046 : RS5.BandZeros ((31208293885 : ℝ) / 65536) ((31245525946 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31208293885 : ℝ) / 65536) ((31245525946 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_046 <;> assumption
