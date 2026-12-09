-- Prove2me | solution 1 for RH1E6S08.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:14:15.224447+00:00
-- url     : https://prove2.me/submissions/093bd363-136c-4391-a630-00e3fc41e287

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3b.hex_fe.Thm_RH1E6S08_part_086_0
import Theorems.hex_84.hex_38.Thm_RH1E6S08_part_086_1
import Theorems.hex_a3.hex_76.Thm_RH1E6S08_part_086_2
import Theorems.hex_c3.hex_ac.Thm_RH1E6S08_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_086 : RS5.BandZeros ((35943190002 : ℝ) / 65536) ((35979968488 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35943190002 : ℝ) / 65536) ((35979968488 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_086 <;> assumption
