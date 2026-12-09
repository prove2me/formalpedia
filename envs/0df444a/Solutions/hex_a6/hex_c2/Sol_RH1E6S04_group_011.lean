-- Prove2me | solution 1 for RH1E6S04.group_011
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:55:37.552882+00:00
-- url     : https://prove2.me/submissions/6027e20a-2905-437d-8759-1fdfd76d18ff

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d7.hex_66.Thm_RH1E6S04_part_011_0
import Theorems.hex_4f.hex_c0.Thm_RH1E6S04_part_011_1
import Theorems.hex_bf.hex_96.Thm_RH1E6S04_part_011_2
import Theorems.hex_7b.hex_6e.Thm_RH1E6S04_part_011_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_011 : RS5.BandZeros ((20087533387 : ℝ) / 65536) ((20126265658 : ℝ) / 65536) 1016 := by
  have g0 := part_011_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_011_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_011_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_011_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20087533387 : ℝ) / 65536) ((20126265658 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_011 <;> assumption
