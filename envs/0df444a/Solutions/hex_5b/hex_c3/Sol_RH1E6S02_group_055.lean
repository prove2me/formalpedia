-- Prove2me | solution 1 for RH1E6S02.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:13:18.469011+00:00
-- url     : https://prove2.me/submissions/2f76d787-e3b7-4cf3-9d97-33d8be018b55

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3b.hex_8d.Thm_RH1E6S02_part_055_0
import Theorems.hex_43.hex_70.Thm_RH1E6S02_part_055_1
import Theorems.hex_d2.hex_7a.Thm_RH1E6S02_part_055_2
import Theorems.hex_b8.hex_26.Thm_RH1E6S02_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_055 : RS5.BandZeros ((15309554071 : ℝ) / 65536) ((15349302271 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15309554071 : ℝ) / 65536) ((15349302271 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_055 <;> assumption
