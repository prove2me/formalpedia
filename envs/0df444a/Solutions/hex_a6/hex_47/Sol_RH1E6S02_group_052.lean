-- Prove2me | solution 1 for RH1E6S02.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:06:08.775892+00:00
-- url     : https://prove2.me/submissions/fb6cfe28-c55d-43d9-8755-afef601a47ef

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e2.hex_3a.Thm_RH1E6S02_part_052_0
import Theorems.hex_12.hex_90.Thm_RH1E6S02_part_052_1
import Theorems.hex_0f.hex_fd.Thm_RH1E6S02_part_052_2
import Theorems.hex_93.hex_72.Thm_RH1E6S02_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_052 : RS5.BandZeros ((15190253793 : ℝ) / 65536) ((15230040015 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15190253793 : ℝ) / 65536) ((15230040015 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_052 <;> assumption
