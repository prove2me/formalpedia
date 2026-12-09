-- Prove2me | solution 1 for RH1E6S17.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:14:58.530931+00:00
-- url     : https://prove2.me/submissions/bda216cf-419f-4bb1-a55f-60d646865bea

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1e.hex_a0.Thm_RH1E6S17_part_079_0
import Theorems.hex_48.hex_a7.Thm_RH1E6S17_part_079_1
import Theorems.hex_74.hex_a4.Thm_RH1E6S17_part_079_2
import Theorems.hex_33.hex_bb.Thm_RH1E6S17_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_079 : RS5.BandZeros ((65025379042 : ℝ) / 65536) ((65060321187 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65025379042 : ℝ) / 65536) ((65060321187 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_079 <;> assumption
