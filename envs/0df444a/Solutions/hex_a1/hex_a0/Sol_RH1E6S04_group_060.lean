-- Prove2me | solution 1 for RH1E6S04.group_060
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:47:53.508085+00:00
-- url     : https://prove2.me/submissions/ae5bc349-927f-4284-b4b2-58959bdaf97a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_30.hex_6a.Thm_RH1E6S04_part_060_0
import Theorems.hex_2b.hex_ac.Thm_RH1E6S04_part_060_1
import Theorems.hex_e9.hex_60.Thm_RH1E6S04_part_060_2
import Theorems.hex_41.hex_16.Thm_RH1E6S04_part_060_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_060 : RS5.BandZeros ((21978511277 : ℝ) / 65536) ((22016952138 : ℝ) / 65536) 1016 := by
  have g0 := part_060_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_060_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_060_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_060_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21978511277 : ℝ) / 65536) ((22016952138 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_060 <;> assumption
