-- Prove2me | solution 1 for RH1E6S14.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:25:39.184599+00:00
-- url     : https://prove2.me/submissions/6e9b9998-5e15-43eb-b54d-33df71ca9d54

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5d.hex_4d.Thm_RH1E6S14_part_065_0
import Theorems.hex_82.hex_67.Thm_RH1E6S14_part_065_1
import Theorems.hex_53.hex_7a.Thm_RH1E6S14_part_065_2
import Theorems.hex_38.hex_3d.Thm_RH1E6S14_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_065 : RS5.BandZeros ((54737999391 : ℝ) / 65536) ((54773486341 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54737999391 : ℝ) / 65536) ((54773486341 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_065 <;> assumption
