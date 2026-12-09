-- Prove2me | solution 1 for RH1E6S09.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T16:13:12.432325+00:00
-- url     : https://prove2.me/submissions/82d05cc9-b7ac-4fd4-9850-20665add5c7e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_8e.Thm_RH1E6S09_part_082_0
import Theorems.hex_40.hex_35.Thm_RH1E6S09_part_082_1
import Theorems.hex_96.hex_6d.Thm_RH1E6S09_part_082_2
import Theorems.hex_1a.hex_fe.Thm_RH1E6S09_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_082 : RS5.BandZeros ((39048696150 : ℝ) / 65536) ((39085193282 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((39048696150 : ℝ) / 65536) ((39085193282 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_082 <;> assumption
