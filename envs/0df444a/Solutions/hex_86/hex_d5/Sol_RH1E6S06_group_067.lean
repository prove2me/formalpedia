-- Prove2me | solution 1 for RH1E6S06.group_067
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:48:24.960179+00:00
-- url     : https://prove2.me/submissions/f747854d-d4ed-4c70-a12a-3f99a9d54b50

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e8.hex_41.Thm_RH1E6S06_part_067_0
import Theorems.hex_b6.hex_4f.Thm_RH1E6S06_part_067_1
import Theorems.hex_20.hex_d3.Thm_RH1E6S06_part_067_2
import Theorems.hex_6f.hex_00.Thm_RH1E6S06_part_067_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_067 : RS5.BandZeros ((28737834966 : ℝ) / 65536) ((28775351134 : ℝ) / 65536) 1016 := by
  have g0 := part_067_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_067_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_067_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_067_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28737834966 : ℝ) / 65536) ((28775351134 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_067 <;> assumption
