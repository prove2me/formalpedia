-- Prove2me | solution 1 for RH1E6S08.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:00:56.684448+00:00
-- url     : https://prove2.me/submissions/e801d968-e9b3-42d0-8be8-3adbbc0b2db9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0e.hex_53.Thm_RH1E6S08_part_081_0
import Theorems.hex_57.hex_61.Thm_RH1E6S08_part_081_1
import Theorems.hex_b2.hex_90.Thm_RH1E6S08_part_081_2
import Theorems.hex_59.hex_e2.Thm_RH1E6S08_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_081 : RS5.BandZeros ((35759294422 : ℝ) / 65536) ((35796085378 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35759294422 : ℝ) / 65536) ((35796085378 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_081 <;> assumption
