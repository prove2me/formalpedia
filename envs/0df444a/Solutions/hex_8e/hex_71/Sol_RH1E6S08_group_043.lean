-- Prove2me | solution 1 for RH1E6S08.group_043
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:16:30.109522+00:00
-- url     : https://prove2.me/submissions/9b906abd-6078-483a-8b98-1305b3dca839

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_69.hex_63.Thm_RH1E6S08_part_043_0
import Theorems.hex_43.hex_77.Thm_RH1E6S08_part_043_1
import Theorems.hex_3a.hex_2d.Thm_RH1E6S08_part_043_2
import Theorems.hex_7c.hex_d8.Thm_RH1E6S08_part_043_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_043 : RS5.BandZeros ((34358839984 : ℝ) / 65536) ((34395756376 : ℝ) / 65536) 1016 := by
  have g0 := part_043_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_043_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_043_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_043_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34358839984 : ℝ) / 65536) ((34395756376 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_043 <;> assumption
