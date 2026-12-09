-- Prove2me | solution 1 for RH1E6S03.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:58:49.635798+00:00
-- url     : https://prove2.me/submissions/0545ae1d-3b80-4a3e-b6de-cd0df0df3ebd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_3d.Thm_RH1E6S03_part_069_0
import Theorems.hex_4c.hex_99.Thm_RH1E6S03_part_069_1
import Theorems.hex_c5.hex_73.Thm_RH1E6S03_part_069_2
import Theorems.hex_d8.hex_2d.Thm_RH1E6S03_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_069 : RS5.BandZeros ((19089502574 : ℝ) / 65536) ((19128466238 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19089502574 : ℝ) / 65536) ((19128466238 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_069 <;> assumption
