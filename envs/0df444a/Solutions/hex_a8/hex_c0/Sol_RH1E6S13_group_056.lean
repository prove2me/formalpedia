-- Prove2me | solution 1 for RH1E6S13.group_056
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:14:08.056947+00:00
-- url     : https://prove2.me/submissions/227d8bec-9764-4cd0-a4d1-ae27670bb767

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c0.hex_07.Thm_RH1E6S13_part_056_0
import Theorems.hex_d2.hex_40.Thm_RH1E6S13_part_056_1
import Theorems.hex_94.hex_68.Thm_RH1E6S13_part_056_2
import Theorems.hex_04.hex_71.Thm_RH1E6S13_part_056_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_056 : RS5.BandZeros ((51152721309 : ℝ) / 65536) ((51188395572 : ℝ) / 65536) 1016 := by
  have g0 := part_056_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_056_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_056_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_056_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51152721309 : ℝ) / 65536) ((51188395572 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_056 <;> assumption
