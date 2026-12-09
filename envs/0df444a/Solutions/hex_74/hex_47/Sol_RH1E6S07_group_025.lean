-- Prove2me | solution 1 for RH1E6S07.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:17:41.854301+00:00
-- url     : https://prove2.me/submissions/e8d357e7-1faf-4046-a0ae-95f24fa7699d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_de.hex_ce.Thm_RH1E6S07_part_025_0
import Theorems.hex_3d.hex_e0.Thm_RH1E6S07_part_025_1
import Theorems.hex_19.hex_ba.Thm_RH1E6S07_part_025_2
import Theorems.hex_5e.hex_b5.Thm_RH1E6S07_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_025 : RS5.BandZeros ((30425471788 : ℝ) / 65536) ((30462795459 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30425471788 : ℝ) / 65536) ((30462795459 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_025 <;> assumption
