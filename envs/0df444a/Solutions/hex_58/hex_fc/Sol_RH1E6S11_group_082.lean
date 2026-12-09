-- Prove2me | solution 1 for RH1E6S11.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:07:17.373512+00:00
-- url     : https://prove2.me/submissions/00cfc6a1-bef2-4e0a-9a98-e51b1bb2cb37

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_66.hex_e2.Thm_RH1E6S11_part_082_0
import Theorems.hex_79.hex_47.Thm_RH1E6S11_part_082_1
import Theorems.hex_91.hex_0a.Thm_RH1E6S11_part_082_2
import Theorems.hex_1b.hex_0f.Thm_RH1E6S11_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_082 : RS5.BandZeros ((45560684668 : ℝ) / 65536) ((45596687791 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45560684668 : ℝ) / 65536) ((45596687791 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_082 <;> assumption
