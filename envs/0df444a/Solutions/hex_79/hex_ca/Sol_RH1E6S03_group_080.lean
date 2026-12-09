-- Prove2me | solution 1 for RH1E6S03.group_080
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:26:00.003686+00:00
-- url     : https://prove2.me/submissions/09247a5c-19aa-4d5f-b9f4-548c68ff9270

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_ff.Thm_RH1E6S03_part_080_0
import Theorems.hex_08.hex_6f.Thm_RH1E6S03_part_080_1
import Theorems.hex_95.hex_a5.Thm_RH1E6S03_part_080_2
import Theorems.hex_c8.hex_4c.Thm_RH1E6S03_part_080_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_080 : RS5.BandZeros ((19517393910 : ℝ) / 65536) ((19556258325 : ℝ) / 65536) 1016 := by
  have g0 := part_080_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_080_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_080_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_080_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19517393910 : ℝ) / 65536) ((19556258325 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_080 <;> assumption
