-- Prove2me | solution 1 for RH1E6S13.group_072
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:24:34.685569+00:00
-- url     : https://prove2.me/submissions/18fdfbc4-d6e2-4ef3-b979-e0b4e7d7f14d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_b8.Thm_RH1E6S13_part_072_0
import Theorems.hex_22.hex_61.Thm_RH1E6S13_part_072_1
import Theorems.hex_7d.hex_be.Thm_RH1E6S13_part_072_2
import Theorems.hex_85.hex_9f.Thm_RH1E6S13_part_072_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_072 : RS5.BandZeros ((51723107174 : ℝ) / 65536) ((51758738990 : ℝ) / 65536) 1016 := by
  have g0 := part_072_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_072_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_072_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_072_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51723107174 : ℝ) / 65536) ((51758738990 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_072 <;> assumption
