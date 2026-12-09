-- Prove2me | solution 1 for RH1E6S08.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:05:52.506192+00:00
-- url     : https://prove2.me/submissions/ea36c42e-c590-46eb-bf38-fb682c832bab

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c8.hex_fc.Thm_RH1E6S08_part_022_0
import Theorems.hex_51.hex_56.Thm_RH1E6S08_part_022_1
import Theorems.hex_60.hex_93.Thm_RH1E6S08_part_022_2
import Theorems.hex_90.hex_14.Thm_RH1E6S08_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_022 : RS5.BandZeros ((33582764464 : ℝ) / 65536) ((33619759678 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33582764464 : ℝ) / 65536) ((33619759678 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_022 <;> assumption
