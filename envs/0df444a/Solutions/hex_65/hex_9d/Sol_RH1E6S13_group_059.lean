-- Prove2me | solution 1 for RH1E6S13.group_059
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:50:38.475316+00:00
-- url     : https://prove2.me/submissions/fc98b884-9522-4128-b8dd-c1672654165a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e7.hex_f1.Thm_RH1E6S13_part_059_0
import Theorems.hex_4e.hex_2e.Thm_RH1E6S13_part_059_1
import Theorems.hex_03.hex_63.Thm_RH1E6S13_part_059_2
import Theorems.hex_06.hex_02.Thm_RH1E6S13_part_059_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_059 : RS5.BandZeros ((51259711417 : ℝ) / 65536) ((51295361781 : ℝ) / 65536) 1016 := by
  have g0 := part_059_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_059_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_059_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_059_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51259711417 : ℝ) / 65536) ((51295361781 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_059 <;> assumption
