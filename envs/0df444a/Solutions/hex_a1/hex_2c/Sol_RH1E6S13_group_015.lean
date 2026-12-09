-- Prove2me | solution 1 for RH1E6S13.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:53:52.784256+00:00
-- url     : https://prove2.me/submissions/ebf8063d-36a4-43ee-959e-f9e5a1d6fbec

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3c.hex_76.Thm_RH1E6S13_part_015_0
import Theorems.hex_cc.hex_48.Thm_RH1E6S13_part_015_1
import Theorems.hex_6f.hex_04.Thm_RH1E6S13_part_015_2
import Theorems.hex_50.hex_40.Thm_RH1E6S13_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_015 : RS5.BandZeros ((49688571638 : ℝ) / 65536) ((49724334406 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49688571638 : ℝ) / 65536) ((49724334406 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_015 <;> assumption
