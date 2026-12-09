-- Prove2me | solution 1 for RH1E6S09.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:07:08.294831+00:00
-- url     : https://prove2.me/submissions/4388fdd4-9dea-4223-bb50-9e9aa3745270

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_93.hex_34.Thm_RH1E6S09_part_038_0
import Theorems.hex_ec.hex_49.Thm_RH1E6S09_part_038_1
import Theorems.hex_c7.hex_73.Thm_RH1E6S09_part_038_2
import Theorems.hex_5c.hex_d7.Thm_RH1E6S09_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_038 : RS5.BandZeros ((37439451755 : ℝ) / 65536) ((37476098288 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37439451755 : ℝ) / 65536) ((37476098288 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_038 <;> assumption
