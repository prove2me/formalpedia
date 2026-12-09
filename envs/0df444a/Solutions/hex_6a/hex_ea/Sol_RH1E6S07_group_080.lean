-- Prove2me | solution 1 for RH1E6S07.group_080
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T03:45:19.434534+00:00
-- url     : https://prove2.me/submissions/758280d7-790b-441d-9dd6-8c70a455372b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8c.hex_9f.Thm_RH1E6S07_part_080_0
import Theorems.hex_01.hex_49.Thm_RH1E6S07_part_080_1
import Theorems.hex_19.hex_96.Thm_RH1E6S07_part_080_2
import Theorems.hex_6f.hex_23.Thm_RH1E6S07_part_080_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_080 : RS5.BandZeros ((32472043305 : ℝ) / 65536) ((32509163709 : ℝ) / 65536) 1016 := by
  have g0 := part_080_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_080_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_080_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_080_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32472043305 : ℝ) / 65536) ((32509163709 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_080 <;> assumption
