-- Prove2me | solution 1 for RH1E6S16.group_087
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:24:58.254701+00:00
-- url     : https://prove2.me/submissions/cde2f21e-915b-4b84-96c3-4712f7afbdbb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4b.hex_af.Thm_RH1E6S16_part_087_0
import Theorems.hex_2d.hex_12.Thm_RH1E6S16_part_087_1
import Theorems.hex_70.hex_52.Thm_RH1E6S16_part_087_2
import Theorems.hex_8a.hex_dc.Thm_RH1E6S16_part_087_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_087 : RS5.BandZeros ((62041577739 : ℝ) / 65536) ((62076680755 : ℝ) / 65536) 1016 := by
  have g0 := part_087_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_087_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_087_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_087_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62041577739 : ℝ) / 65536) ((62076680755 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_087 <;> assumption
