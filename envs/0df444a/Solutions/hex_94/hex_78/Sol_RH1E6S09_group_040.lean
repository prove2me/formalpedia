-- Prove2me | solution 1 for RH1E6S09.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:12:37.550162+00:00
-- url     : https://prove2.me/submissions/fb1f395f-4203-4d9a-86bc-57a7486f23fe

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e3.hex_fa.Thm_RH1E6S09_part_040_0
import Theorems.hex_36.hex_a1.Thm_RH1E6S09_part_040_1
import Theorems.hex_75.hex_a3.Thm_RH1E6S09_part_040_2
import Theorems.hex_31.hex_48.Thm_RH1E6S09_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_040 : RS5.BandZeros ((37512714738 : ℝ) / 65536) ((37549369453 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37512714738 : ℝ) / 65536) ((37549369453 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_040 <;> assumption
