-- Prove2me | solution 1 for RH1E6S11.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:19:21.824814+00:00
-- url     : https://prove2.me/submissions/60f2ff40-880b-4236-993f-307309ab0e12

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_02.hex_53.Thm_RH1E6S11_part_086_0
import Theorems.hex_5e.hex_cd.Thm_RH1E6S11_part_086_1
import Theorems.hex_d8.hex_e2.Thm_RH1E6S11_part_086_2
import Theorems.hex_c9.hex_e8.Thm_RH1E6S11_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_086 : RS5.BandZeros ((45704753377 : ℝ) / 65536) ((45740773303 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45704753377 : ℝ) / 65536) ((45740773303 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_086 <;> assumption
