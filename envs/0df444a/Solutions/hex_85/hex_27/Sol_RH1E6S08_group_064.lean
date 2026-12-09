-- Prove2me | solution 1 for RH1E6S08.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:13:42.711768+00:00
-- url     : https://prove2.me/submissions/0d0ea819-3484-4c59-bb71-05b8856f03e8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cc.hex_09.Thm_RH1E6S08_part_064_0
import Theorems.hex_bc.hex_9f.Thm_RH1E6S08_part_064_1
import Theorems.hex_52.hex_5f.Thm_RH1E6S08_part_064_2
import Theorems.hex_22.hex_74.Thm_RH1E6S08_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_064 : RS5.BandZeros ((35133378975 : ℝ) / 65536) ((35170228473 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35133378975 : ℝ) / 65536) ((35170228473 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_064 <;> assumption
