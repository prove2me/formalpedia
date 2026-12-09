-- Prove2me | solution 1 for RH1E6S01.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:49:01.380284+00:00
-- url     : https://prove2.me/submissions/4786c359-ff81-4877-9e48-28bfe8e9720c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b0.hex_47.Thm_RH1E6S01_part_009_0
import Theorems.hex_95.hex_38.Thm_RH1E6S01_part_009_1
import Theorems.hex_8e.hex_89.Thm_RH1E6S01_part_009_2
import Theorems.hex_7e.hex_5d.Thm_RH1E6S01_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_009 : RS5.BandZeros ((10203230324 : ℝ) / 65536) ((10244561368 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10203230324 : ℝ) / 65536) ((10244561368 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_009 <;> assumption
