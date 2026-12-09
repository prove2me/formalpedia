-- Prove2me | solution 1 for RH1E6S13.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:43:49.034829+00:00
-- url     : https://prove2.me/submissions/ad1a12ce-b22b-4297-b295-62dcac6c921e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_57.hex_9c.Thm_RH1E6S13_part_022_0
import Theorems.hex_ed.hex_8e.Thm_RH1E6S13_part_022_1
import Theorems.hex_f5.hex_10.Thm_RH1E6S13_part_022_2
import Theorems.hex_57.hex_76.Thm_RH1E6S13_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_022 : RS5.BandZeros ((49938812157 : ℝ) / 65536) ((49974541996 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49938812157 : ℝ) / 65536) ((49974541996 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_022 <;> assumption
