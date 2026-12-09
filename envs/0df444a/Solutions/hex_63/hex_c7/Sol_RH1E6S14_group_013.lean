-- Prove2me | solution 1 for RH1E6S14.group_013
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:23:34.309528+00:00
-- url     : https://prove2.me/submissions/ed2bf667-f5b5-434c-8148-901317e1496b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0b.hex_57.Thm_RH1E6S14_part_013_0
import Theorems.hex_f4.hex_86.Thm_RH1E6S14_part_013_1
import Theorems.hex_76.hex_3e.Thm_RH1E6S14_part_013_2
import Theorems.hex_dc.hex_5c.Thm_RH1E6S14_part_013_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_013 : RS5.BandZeros ((52891301071 : ℝ) / 65536) ((52926874230 : ℝ) / 65536) 1016 := by
  have g0 := part_013_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_013_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_013_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_013_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52891301071 : ℝ) / 65536) ((52926874230 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_013 <;> assumption
