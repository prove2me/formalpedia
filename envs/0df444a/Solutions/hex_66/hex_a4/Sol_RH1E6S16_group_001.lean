-- Prove2me | solution 1 for RH1E6S16.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:05:32.035778+00:00
-- url     : https://prove2.me/submissions/409f1a85-09eb-4acd-84f3-10b42e36aaf4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e6.hex_e2.Thm_RH1E6S16_part_001_0
import Theorems.hex_94.hex_7f.Thm_RH1E6S16_part_001_1
import Theorems.hex_0d.hex_97.Thm_RH1E6S16_part_001_2
import Theorems.hex_6f.hex_3f.Thm_RH1E6S16_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_001 : RS5.BandZeros ((59017629104 : ℝ) / 65536) ((59052856022 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59017629104 : ℝ) / 65536) ((59052856022 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_001 <;> assumption
