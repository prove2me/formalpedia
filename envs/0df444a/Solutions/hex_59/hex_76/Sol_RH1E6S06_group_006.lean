-- Prove2me | solution 1 for RH1E6S06.group_006
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:38:09.018558+00:00
-- url     : https://prove2.me/submissions/269cb525-8ede-4bcf-a421-fb9029738056

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bc.hex_d9.Thm_RH1E6S06_part_006_0
import Theorems.hex_d4.hex_09.Thm_RH1E6S06_part_006_1
import Theorems.hex_24.hex_c4.Thm_RH1E6S06_part_006_2
import Theorems.hex_44.hex_07.Thm_RH1E6S06_part_006_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_006 : RS5.BandZeros ((26441240734 : ℝ) / 65536) ((26479033152 : ℝ) / 65536) 1016 := by
  have g0 := part_006_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_006_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_006_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_006_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26441240734 : ℝ) / 65536) ((26479033152 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_006 <;> assumption
