-- Prove2me | solution 1 for RH1E6S11.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:53:38.425037+00:00
-- url     : https://prove2.me/submissions/6d9edd54-01cb-4698-842a-742fbb2623a8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_37.hex_e1.Thm_RH1E6S11_part_036_0
import Theorems.hex_98.hex_67.Thm_RH1E6S11_part_036_1
import Theorems.hex_91.hex_38.Thm_RH1E6S11_part_036_2
import Theorems.hex_08.hex_e7.Thm_RH1E6S11_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_036 : RS5.BandZeros ((43901034289 : ℝ) / 65536) ((43937197215 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43901034289 : ℝ) / 65536) ((43937197215 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_036 <;> assumption
