-- Prove2me | solution 1 for RH1E6S13.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:53:54.816896+00:00
-- url     : https://prove2.me/submissions/b958f167-4e9c-4523-86a6-816679db4037

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_27.hex_65.Thm_RH1E6S13_part_016_0
import Theorems.hex_b0.hex_60.Thm_RH1E6S13_part_016_1
import Theorems.hex_53.hex_cb.Thm_RH1E6S13_part_016_2
import Theorems.hex_87.hex_e9.Thm_RH1E6S13_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_016 : RS5.BandZeros ((49724334406 : ℝ) / 65536) ((49760077381 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49724334406 : ℝ) / 65536) ((49760077381 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_016 <;> assumption
