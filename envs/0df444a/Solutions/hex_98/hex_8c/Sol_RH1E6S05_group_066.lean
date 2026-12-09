-- Prove2me | solution 1 for RH1E6S05.group_066
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:02:49.166896+00:00
-- url     : https://prove2.me/submissions/6cf5a997-733e-43b2-ba67-afdc1ae10100

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_79.hex_c9.Thm_RH1E6S05_part_066_0
import Theorems.hex_fb.hex_a3.Thm_RH1E6S05_part_066_1
import Theorems.hex_bc.hex_b8.Thm_RH1E6S05_part_066_2
import Theorems.hex_2b.hex_1a.Thm_RH1E6S05_part_066_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_066 : RS5.BandZeros ((25452196302 : ℝ) / 65536) ((25490098347 : ℝ) / 65536) 1016 := by
  have g0 := part_066_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_066_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_066_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_066_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25452196302 : ℝ) / 65536) ((25490098347 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_066 <;> assumption
