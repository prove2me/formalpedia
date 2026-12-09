-- Prove2me | solution 1 for RH1E6S00.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:04:48.72733+00:00
-- url     : https://prove2.me/submissions/dbd5dd62-f36f-4ccb-b8ac-362320adf186

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a1.hex_28.Thm_RH1E6S00_part_004_0
import Theorems.hex_b2.hex_b9.Thm_RH1E6S00_part_004_1
import Theorems.hex_1d.hex_04.Thm_RH1E6S00_part_004_2
import Theorems.hex_bd.hex_87.Thm_RH1E6S00_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_004 : RS5.BandZeros ((6726351348 : ℝ) / 65536) ((6769462624 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((6726351348 : ℝ) / 65536) ((6769462624 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_004 <;> assumption
