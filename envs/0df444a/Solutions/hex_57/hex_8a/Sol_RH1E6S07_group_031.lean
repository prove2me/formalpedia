-- Prove2me | solution 1 for RH1E6S07.group_031
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:34:31.987195+00:00
-- url     : https://prove2.me/submissions/a4238aa5-a032-4c55-b76a-cc40450b4032

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2e.hex_c4.Thm_RH1E6S07_part_031_0
import Theorems.hex_9d.hex_41.Thm_RH1E6S07_part_031_1
import Theorems.hex_13.hex_2a.Thm_RH1E6S07_part_031_2
import Theorems.hex_5c.hex_23.Thm_RH1E6S07_part_031_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_031 : RS5.BandZeros ((30649329172 : ℝ) / 65536) ((30686608612 : ℝ) / 65536) 1016 := by
  have g0 := part_031_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_031_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_031_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_031_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30649329172 : ℝ) / 65536) ((30686608612 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_031 <;> assumption
