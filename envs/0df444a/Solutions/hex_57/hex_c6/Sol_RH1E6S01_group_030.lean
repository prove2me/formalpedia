-- Prove2me | solution 1 for RH1E6S01.group_030
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:31:23.937672+00:00
-- url     : https://prove2.me/submissions/dfaacaf6-b9bf-40d3-b972-9c01d97628b9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_05.hex_0d.Thm_RH1E6S01_part_030_0
import Theorems.hex_1a.hex_d6.Thm_RH1E6S01_part_030_1
import Theorems.hex_58.hex_84.Thm_RH1E6S01_part_030_2
import Theorems.hex_22.hex_36.Thm_RH1E6S01_part_030_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_030 : RS5.BandZeros ((11068025071 : ℝ) / 65536) ((11109047366 : ℝ) / 65536) 1016 := by
  have g0 := part_030_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_030_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_030_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_030_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11068025071 : ℝ) / 65536) ((11109047366 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_030 <;> assumption
