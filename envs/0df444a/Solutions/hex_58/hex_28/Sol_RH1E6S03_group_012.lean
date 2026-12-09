-- Prove2me | solution 1 for RH1E6S03.group_012
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:50:56.847027+00:00
-- url     : https://prove2.me/submissions/405e725f-1cb8-4f38-bdab-8ff895609ba2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7d.hex_81.Thm_RH1E6S03_part_012_0
import Theorems.hex_14.hex_98.Thm_RH1E6S03_part_012_1
import Theorems.hex_3e.hex_42.Thm_RH1E6S03_part_012_2
import Theorems.hex_ad.hex_54.Thm_RH1E6S03_part_012_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_012 : RS5.BandZeros ((16857371050 : ℝ) / 65536) ((16896751590 : ℝ) / 65536) 1016 := by
  have g0 := part_012_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_012_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_012_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_012_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((16857371050 : ℝ) / 65536) ((16896751590 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_012 <;> assumption
