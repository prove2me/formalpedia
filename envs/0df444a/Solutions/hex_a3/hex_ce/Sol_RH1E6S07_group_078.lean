-- Prove2me | solution 1 for RH1E6S07.group_078
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T03:35:56.978854+00:00
-- url     : https://prove2.me/submissions/2a71e175-b811-4cd8-91ed-59aed7f2735d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bc.hex_b1.Thm_RH1E6S07_part_078_0
import Theorems.hex_fc.hex_cb.Thm_RH1E6S07_part_078_1
import Theorems.hex_66.hex_fe.Thm_RH1E6S07_part_078_2
import Theorems.hex_a3.hex_72.Thm_RH1E6S07_part_078_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_078 : RS5.BandZeros ((32397831944 : ℝ) / 65536) ((32434948972 : ℝ) / 65536) 1016 := by
  have g0 := part_078_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_078_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_078_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_078_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32397831944 : ℝ) / 65536) ((32434948972 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_078 <;> assumption
