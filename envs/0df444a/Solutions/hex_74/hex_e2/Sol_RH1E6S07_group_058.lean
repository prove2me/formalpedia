-- Prove2me | solution 1 for RH1E6S07.group_058
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:51:58.440449+00:00
-- url     : https://prove2.me/submissions/25eac516-426b-4ef0-8a1c-fccfff7e0790

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bd.hex_9a.Thm_RH1E6S07_part_058_0
import Theorems.hex_47.hex_a8.Thm_RH1E6S07_part_058_1
import Theorems.hex_9a.hex_bf.Thm_RH1E6S07_part_058_2
import Theorems.hex_ef.hex_87.Thm_RH1E6S07_part_058_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_058 : RS5.BandZeros ((31654844142 : ℝ) / 65536) ((31692012662 : ℝ) / 65536) 1016 := by
  have g0 := part_058_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_058_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_058_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_058_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31654844142 : ℝ) / 65536) ((31692012662 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_058 <;> assumption
