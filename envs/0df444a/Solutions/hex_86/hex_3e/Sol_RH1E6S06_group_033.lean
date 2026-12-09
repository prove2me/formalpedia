-- Prove2me | solution 1 for RH1E6S06.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:46:18.589074+00:00
-- url     : https://prove2.me/submissions/0ba4a758-ee8f-438b-8365-eefe473bbdd4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8a.hex_a6.Thm_RH1E6S06_part_033_0
import Theorems.hex_83.hex_2a.Thm_RH1E6S06_part_033_1
import Theorems.hex_15.hex_40.Thm_RH1E6S06_part_033_2
import Theorems.hex_01.hex_af.Thm_RH1E6S06_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_033 : RS5.BandZeros ((27459886807 : ℝ) / 65536) ((27497578957 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27459886807 : ℝ) / 65536) ((27497578957 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_033 <;> assumption
