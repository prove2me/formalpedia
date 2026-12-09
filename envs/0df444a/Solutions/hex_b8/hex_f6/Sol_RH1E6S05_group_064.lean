-- Prove2me | solution 1 for RH1E6S05.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:55:00.171216+00:00
-- url     : https://prove2.me/submissions/59ea0a51-5a85-49c6-8ca8-6b063144e316

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_86.hex_35.Thm_RH1E6S05_part_064_0
import Theorems.hex_19.hex_81.Thm_RH1E6S05_part_064_1
import Theorems.hex_31.hex_f8.Thm_RH1E6S05_part_064_2
import Theorems.hex_45.hex_6a.Thm_RH1E6S05_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_064 : RS5.BandZeros ((25376339517 : ℝ) / 65536) ((25414270475 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25376339517 : ℝ) / 65536) ((25414270475 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_064 <;> assumption
