-- Prove2me | solution 1 for RH1E6S03.group_028
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:25:25.142769+00:00
-- url     : https://prove2.me/submissions/9d4bb9c1-8485-4f4c-9fd4-071753826292

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_95.hex_ad.Thm_RH1E6S03_part_028_0
import Theorems.hex_b2.hex_0d.Thm_RH1E6S03_part_028_1
import Theorems.hex_96.hex_27.Thm_RH1E6S03_part_028_2
import Theorems.hex_bd.hex_d7.Thm_RH1E6S03_part_028_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_028 : RS5.BandZeros ((17486582104 : ℝ) / 65536) ((17525837063 : ℝ) / 65536) 1016 := by
  have g0 := part_028_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_028_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_028_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_028_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17486582104 : ℝ) / 65536) ((17525837063 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_028 <;> assumption
