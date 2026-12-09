-- Prove2me | solution 1 for RH1E6S09.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:31:51.791476+00:00
-- url     : https://prove2.me/submissions/2d9f8fef-908e-42ee-a615-08cdf96bd137

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c7.hex_ab.Thm_RH1E6S09_part_061_0
import Theorems.hex_7f.hex_6f.Thm_RH1E6S09_part_061_1
import Theorems.hex_95.hex_f2.Thm_RH1E6S09_part_061_2
import Theorems.hex_53.hex_1f.Thm_RH1E6S09_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_061 : RS5.BandZeros ((38281379578 : ℝ) / 65536) ((38317960712 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38281379578 : ℝ) / 65536) ((38317960712 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_061 <;> assumption
