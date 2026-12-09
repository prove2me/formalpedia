-- Prove2me | solution 1 for RH1E6S13.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T22:50:30.749597+00:00
-- url     : https://prove2.me/submissions/22805698-1e95-4783-a65f-61360da5e8e4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_34.hex_92.Thm_RH1E6S13_part_036_0
import Theorems.hex_bb.hex_0b.Thm_RH1E6S13_part_036_1
import Theorems.hex_21.hex_f3.Thm_RH1E6S13_part_036_2
import Theorems.hex_c0.hex_14.Thm_RH1E6S13_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_036 : RS5.BandZeros ((50438946278 : ℝ) / 65536) ((50474672097 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50438946278 : ℝ) / 65536) ((50474672097 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_036 <;> assumption
