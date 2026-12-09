-- Prove2me | solution 1 for RH1E6S11.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:18:32.144801+00:00
-- url     : https://prove2.me/submissions/b97268a3-179c-4603-a1d8-02bcf1a13036

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f9.hex_42.Thm_RH1E6S11_part_065_0
import Theorems.hex_78.hex_bd.Thm_RH1E6S11_part_065_1
import Theorems.hex_84.hex_16.Thm_RH1E6S11_part_065_2
import Theorems.hex_49.hex_d0.Thm_RH1E6S11_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_065 : RS5.BandZeros ((44947944152 : ℝ) / 65536) ((44984024773 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44947944152 : ℝ) / 65536) ((44984024773 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_065 <;> assumption
