-- Prove2me | solution 1 for RH1E6S10.group_006
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:42:33.291971+00:00
-- url     : https://prove2.me/submissions/be1dd108-4519-4226-aa4d-ac2096164cc7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a2.hex_e3.Thm_RH1E6S10_part_006_0
import Theorems.hex_f8.hex_ab.Thm_RH1E6S10_part_006_1
import Theorems.hex_e3.hex_99.Thm_RH1E6S10_part_006_2
import Theorems.hex_54.hex_93.Thm_RH1E6S10_part_006_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_006 : RS5.BandZeros ((39540476769 : ℝ) / 65536) ((39576942366 : ℝ) / 65536) 1016 := by
  have g0 := part_006_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_006_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_006_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_006_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39540476769 : ℝ) / 65536) ((39576942366 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_006 <;> assumption
