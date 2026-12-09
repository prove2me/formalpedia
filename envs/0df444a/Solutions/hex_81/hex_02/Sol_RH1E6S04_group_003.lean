-- Prove2me | solution 1 for RH1E6S04.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:40:47.960995+00:00
-- url     : https://prove2.me/submissions/8c6847e5-1740-447b-b256-2da9a1987605

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_97.hex_34.Thm_RH1E6S04_part_003_0
import Theorems.hex_5e.hex_41.Thm_RH1E6S04_part_003_1
import Theorems.hex_80.hex_a9.Thm_RH1E6S04_part_003_2
import Theorems.hex_dd.hex_ff.Thm_RH1E6S04_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_003 : RS5.BandZeros ((19777271878 : ℝ) / 65536) ((19816079111 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19777271878 : ℝ) / 65536) ((19816079111 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_003 <;> assumption
