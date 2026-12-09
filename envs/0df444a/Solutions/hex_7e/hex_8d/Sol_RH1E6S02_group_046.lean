-- Prove2me | solution 1 for RH1E6S02.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:53:57.693644+00:00
-- url     : https://prove2.me/submissions/463a5fcc-f7d4-46d1-9a89-8a453aff6ed6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7d.hex_1e.Thm_RH1E6S02_part_046_0
import Theorems.hex_1e.hex_8b.Thm_RH1E6S02_part_046_1
import Theorems.hex_0a.hex_74.Thm_RH1E6S02_part_046_2
import Theorems.hex_29.hex_27.Thm_RH1E6S02_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_046 : RS5.BandZeros ((14951375148 : ℝ) / 65536) ((14991202557 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14951375148 : ℝ) / 65536) ((14991202557 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_046 <;> assumption
