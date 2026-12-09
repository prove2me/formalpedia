-- Prove2me | solution 1 for RH1E6S13.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:04:36.18099+00:00
-- url     : https://prove2.me/submissions/3a3f0f60-cb0e-4065-8728-584594e1797c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_87.hex_45.Thm_RH1E6S13_part_040_0
import Theorems.hex_ae.hex_4c.Thm_RH1E6S13_part_040_1
import Theorems.hex_d6.hex_0e.Thm_RH1E6S13_part_040_2
import Theorems.hex_00.hex_b1.Thm_RH1E6S13_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_040 : RS5.BandZeros ((50581775123 : ℝ) / 65536) ((50617492325 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50581775123 : ℝ) / 65536) ((50617492325 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_040 <;> assumption
