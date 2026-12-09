-- Prove2me | solution 1 for RH1E6S15.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:36:44.115498+00:00
-- url     : https://prove2.me/submissions/3dd0cc52-9717-440a-8d1f-967a00c64539

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8c.hex_7c.Thm_RH1E6S15_part_010_0
import Theorems.hex_ba.hex_f0.Thm_RH1E6S15_part_010_1
import Theorems.hex_08.hex_3e.Thm_RH1E6S15_part_010_2
import Theorems.hex_6f.hex_44.Thm_RH1E6S15_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_010 : RS5.BandZeros ((56059553844 : ℝ) / 65536) ((56094943083 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56059553844 : ℝ) / 65536) ((56094943083 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_010 <;> assumption
