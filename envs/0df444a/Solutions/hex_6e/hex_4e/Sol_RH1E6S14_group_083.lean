-- Prove2me | solution 1 for RH1E6S14.group_083
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:25:34.80933+00:00
-- url     : https://prove2.me/submissions/9d5b5aa9-e68b-48bf-9f1d-57712de93049

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_f5.Thm_RH1E6S14_part_083_0
import Theorems.hex_88.hex_14.Thm_RH1E6S14_part_083_1
import Theorems.hex_f6.hex_0d.Thm_RH1E6S14_part_083_2
import Theorems.hex_4a.hex_50.Thm_RH1E6S14_part_083_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_083 : RS5.BandZeros ((55376002155 : ℝ) / 65536) ((55411420933 : ℝ) / 65536) 1016 := by
  have g0 := part_083_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_083_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_083_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_083_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55376002155 : ℝ) / 65536) ((55411420933 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_083 <;> assumption
