-- Prove2me | solution 1 for RH1E6S08.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:08:08.424359+00:00
-- url     : https://prove2.me/submissions/78023f17-56b1-45ec-b070-c74327e0db81

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e8.hex_5a.Thm_RH1E6S08_part_040_0
import Theorems.hex_b2.hex_38.Thm_RH1E6S08_part_040_1
import Theorems.hex_c2.hex_4b.Thm_RH1E6S08_part_040_2
import Theorems.hex_93.hex_17.Thm_RH1E6S08_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_040 : RS5.BandZeros ((34248075062 : ℝ) / 65536) ((34285011192 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34248075062 : ℝ) / 65536) ((34285011192 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_040 <;> assumption
