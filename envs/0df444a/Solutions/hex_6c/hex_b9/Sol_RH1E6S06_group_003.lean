-- Prove2me | solution 1 for RH1E6S06.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:30:09.196503+00:00
-- url     : https://prove2.me/submissions/2cdd2c97-2a29-4e9a-8076-812988650b6d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_56.hex_60.Thm_RH1E6S06_part_003_0
import Theorems.hex_5f.hex_9a.Thm_RH1E6S06_part_003_1
import Theorems.hex_9a.hex_2e.Thm_RH1E6S06_part_003_2
import Theorems.hex_76.hex_a1.Thm_RH1E6S06_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_003 : RS5.BandZeros ((26327852195 : ℝ) / 65536) ((26365656292 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26327852195 : ℝ) / 65536) ((26365656292 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_003 <;> assumption
