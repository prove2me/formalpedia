-- Prove2me | solution 1 for RH1E6S11.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:27:04.020742+00:00
-- url     : https://prove2.me/submissions/1155f0fc-0ff5-4696-8fe4-71ffe2ee28d1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_39.hex_15.Thm_RH1E6S11_part_068_0
import Theorems.hex_31.hex_34.Thm_RH1E6S11_part_068_1
import Theorems.hex_a7.hex_2e.Thm_RH1E6S11_part_068_2
import Theorems.hex_47.hex_42.Thm_RH1E6S11_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_068 : RS5.BandZeros ((45056134172 : ℝ) / 65536) ((45092189577 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45056134172 : ℝ) / 65536) ((45092189577 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_068 <;> assumption
