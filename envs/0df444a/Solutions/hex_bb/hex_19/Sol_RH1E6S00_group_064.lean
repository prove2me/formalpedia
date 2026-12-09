-- Prove2me | solution 1 for RH1E6S00.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:04:04.39334+00:00
-- url     : https://prove2.me/submissions/666a6f20-fd57-4800-8ae5-c0eef758388e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_11.Thm_RH1E6S00_part_064_0
import Theorems.hex_a0.hex_1a.Thm_RH1E6S00_part_064_1
import Theorems.hex_d3.hex_98.Thm_RH1E6S00_part_064_2
import Theorems.hex_00.hex_17.Thm_RH1E6S00_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_064 : RS5.BandZeros ((9269598844 : ℝ) / 65536) ((9311324642 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9269598844 : ℝ) / 65536) ((9311324642 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_064 <;> assumption
