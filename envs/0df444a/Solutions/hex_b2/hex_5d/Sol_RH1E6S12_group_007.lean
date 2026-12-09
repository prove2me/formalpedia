-- Prove2me | solution 1 for RH1E6S12.group_007
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:56:44.442921+00:00
-- url     : https://prove2.me/submissions/ca7f3980-2d73-423a-b1eb-daa6b8ce79d1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_db.hex_e2.Thm_RH1E6S12_part_007_0
import Theorems.hex_93.hex_12.Thm_RH1E6S12_part_007_1
import Theorems.hex_e9.hex_49.Thm_RH1E6S12_part_007_2
import Theorems.hex_a9.hex_89.Thm_RH1E6S12_part_007_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_007 : RS5.BandZeros ((46127153456 : ℝ) / 65536) ((46163146075 : ℝ) / 65536) 1016 := by
  have g0 := part_007_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_007_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_007_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_007_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46127153456 : ℝ) / 65536) ((46163146075 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_007 <;> assumption
