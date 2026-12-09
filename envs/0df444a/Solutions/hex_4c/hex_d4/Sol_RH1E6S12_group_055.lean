-- Prove2me | solution 1 for RH1E6S12.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:19:56.495267+00:00
-- url     : https://prove2.me/submissions/559c5b1f-3355-480e-b8cc-3d88f9165761

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_69.hex_3a.Thm_RH1E6S12_part_055_0
import Theorems.hex_fd.hex_9d.Thm_RH1E6S12_part_055_1
import Theorems.hex_d5.hex_32.Thm_RH1E6S12_part_055_2
import Theorems.hex_2e.hex_8d.Thm_RH1E6S12_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_055 : RS5.BandZeros ((47851639103 : ℝ) / 65536) ((47887509740 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47851639103 : ℝ) / 65536) ((47887509740 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_055 <;> assumption
