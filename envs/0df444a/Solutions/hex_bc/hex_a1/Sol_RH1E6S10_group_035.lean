-- Prove2me | solution 1 for RH1E6S10.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T23:05:00.936866+00:00
-- url     : https://prove2.me/submissions/74c54470-4a81-490c-8a6c-9f5bebe4d9c9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_77.hex_08.Thm_RH1E6S10_part_035_0
import Theorems.hex_63.hex_d8.Thm_RH1E6S10_part_035_1
import Theorems.hex_3b.hex_1e.Thm_RH1E6S10_part_035_2
import Theorems.hex_5e.hex_5d.Thm_RH1E6S10_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_035 : RS5.BandZeros ((40596811453 : ℝ) / 65536) ((40633184534 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40596811453 : ℝ) / 65536) ((40633184534 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_035 <;> assumption
