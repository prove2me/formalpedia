-- Prove2me | solution 1 for RH1E6S03.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:20:21.289534+00:00
-- url     : https://prove2.me/submissions/a8e992cf-d390-47c9-afd0-e63751598697

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_be.hex_65.Thm_RH1E6S03_part_027_0
import Theorems.hex_f7.hex_19.Thm_RH1E6S03_part_027_1
import Theorems.hex_39.hex_22.Thm_RH1E6S03_part_027_2
import Theorems.hex_af.hex_77.Thm_RH1E6S03_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_027 : RS5.BandZeros ((17447328537 : ℝ) / 65536) ((17486582104 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17447328537 : ℝ) / 65536) ((17486582104 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_027 <;> assumption
