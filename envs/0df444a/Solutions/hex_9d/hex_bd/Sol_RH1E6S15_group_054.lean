-- Prove2me | solution 1 for RH1E6S15.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:22:15.188525+00:00
-- url     : https://prove2.me/submissions/ec015dab-e0b6-43e6-8558-3245e973c245

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_78.hex_07.Thm_RH1E6S15_part_054_0
import Theorems.hex_b1.hex_51.Thm_RH1E6S15_part_054_1
import Theorems.hex_d2.hex_75.Thm_RH1E6S15_part_054_2
import Theorems.hex_91.hex_cc.Thm_RH1E6S15_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_054 : RS5.BandZeros ((57614937962 : ℝ) / 65536) ((57650221345 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57614937962 : ℝ) / 65536) ((57650221345 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_054 <;> assumption
