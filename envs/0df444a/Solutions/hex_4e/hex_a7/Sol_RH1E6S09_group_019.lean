-- Prove2me | solution 1 for RH1E6S09.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:14:53.463233+00:00
-- url     : https://prove2.me/submissions/62ca95e1-b40d-4fec-9888-294ba253a0ae

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f3.hex_2c.Thm_RH1E6S09_part_019_0
import Theorems.hex_87.hex_55.Thm_RH1E6S09_part_019_1
import Theorems.hex_cf.hex_25.Thm_RH1E6S09_part_019_2
import Theorems.hex_6c.hex_bd.Thm_RH1E6S09_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_019 : RS5.BandZeros ((36742703954 : ℝ) / 65536) ((36779414036 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36742703954 : ℝ) / 65536) ((36779414036 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_019 <;> assumption
