-- Prove2me | solution 1 for RH1E6S06.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:03:57.344688+00:00
-- url     : https://prove2.me/submissions/92918bf7-b2ed-4b4f-87cb-b3855212d557

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ce.hex_4d.Thm_RH1E6S06_part_016_0
import Theorems.hex_27.hex_7e.Thm_RH1E6S06_part_016_1
import Theorems.hex_14.hex_f6.Thm_RH1E6S06_part_016_2
import Theorems.hex_7b.hex_10.Thm_RH1E6S06_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_016 : RS5.BandZeros ((26818930495 : ℝ) / 65536) ((26856684108 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26818930495 : ℝ) / 65536) ((26856684108 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_016 <;> assumption
