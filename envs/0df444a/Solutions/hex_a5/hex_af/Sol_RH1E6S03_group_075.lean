-- Prove2me | solution 1 for RH1E6S03.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:11:07.367558+00:00
-- url     : https://prove2.me/submissions/85940972-a0c5-4ea3-873b-dc836e9b420d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_02.Thm_RH1E6S03_part_075_0
import Theorems.hex_43.hex_9c.Thm_RH1E6S03_part_075_1
import Theorems.hex_84.hex_f6.Thm_RH1E6S03_part_075_2
import Theorems.hex_14.hex_4e.Thm_RH1E6S03_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_075 : RS5.BandZeros ((19323001907 : ℝ) / 65536) ((19361902446 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19323001907 : ℝ) / 65536) ((19361902446 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_075 <;> assumption
