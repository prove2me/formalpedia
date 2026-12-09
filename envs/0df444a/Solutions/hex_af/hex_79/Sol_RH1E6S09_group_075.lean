-- Prove2me | solution 1 for RH1E6S09.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:07:38.110367+00:00
-- url     : https://prove2.me/submissions/3591620d-8bc1-4e02-8bba-93be3daa3793

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_52.hex_44.Thm_RH1E6S09_part_075_0
import Theorems.hex_3b.hex_d5.Thm_RH1E6S09_part_075_1
import Theorems.hex_fe.hex_90.Thm_RH1E6S09_part_075_2
import Theorems.hex_2d.hex_a6.Thm_RH1E6S09_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_075 : RS5.BandZeros ((38793078942 : ℝ) / 65536) ((38829598299 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38793078942 : ℝ) / 65536) ((38829598299 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_075 <;> assumption
