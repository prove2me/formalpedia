-- Prove2me | solution 1 for RH1E6S09.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T14:41:26.364995+00:00
-- url     : https://prove2.me/submissions/3be5e5c8-528e-4033-b2ef-ae70f77420dc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_51.hex_64.Thm_RH1E6S09_part_071_0
import Theorems.hex_97.hex_dd.Thm_RH1E6S09_part_071_1
import Theorems.hex_5f.hex_a3.Thm_RH1E6S09_part_071_2
import Theorems.hex_c8.hex_21.Thm_RH1E6S09_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_071 : RS5.BandZeros ((38646936619 : ℝ) / 65536) ((38683483045 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38646936619 : ℝ) / 65536) ((38683483045 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_071 <;> assumption
