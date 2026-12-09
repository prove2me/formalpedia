-- Prove2me | solution 1 for RH1E6S04.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:49:43.747907+00:00
-- url     : https://prove2.me/submissions/d4907eb4-5ba4-4491-b482-af7373724868

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8c.hex_af.Thm_RH1E6S04_part_076_0
import Theorems.hex_2e.hex_c8.Thm_RH1E6S04_part_076_1
import Theorems.hex_42.hex_55.Thm_RH1E6S04_part_076_2
import Theorems.hex_21.hex_f4.Thm_RH1E6S04_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_076 : RS5.BandZeros ((22592691442 : ℝ) / 65536) ((22631035314 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22592691442 : ℝ) / 65536) ((22631035314 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_076 <;> assumption
