-- Prove2me | solution 1 for RH1E6S03.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:48:25.801012+00:00
-- url     : https://prove2.me/submissions/5278edd4-05cb-46da-ac37-e0529d196c36

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_28.hex_37.Thm_RH1E6S03_part_009_0
import Theorems.hex_42.hex_3a.Thm_RH1E6S03_part_009_1
import Theorems.hex_06.hex_93.Thm_RH1E6S03_part_009_2
import Theorems.hex_d5.hex_d5.Thm_RH1E6S03_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_009 : RS5.BandZeros ((16739138537 : ℝ) / 65536) ((16778545158 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((16739138537 : ℝ) / 65536) ((16778545158 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_009 <;> assumption
