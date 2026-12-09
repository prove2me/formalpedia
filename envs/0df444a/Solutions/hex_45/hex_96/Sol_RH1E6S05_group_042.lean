-- Prove2me | solution 1 for RH1E6S05.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:14:13.377021+00:00
-- url     : https://prove2.me/submissions/324938b5-39a5-4ae5-8aef-229a40b991c0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2b.hex_27.Thm_RH1E6S05_part_042_0
import Theorems.hex_7e.hex_03.Thm_RH1E6S05_part_042_1
import Theorems.hex_57.hex_29.Thm_RH1E6S05_part_042_2
import Theorems.hex_cd.hex_3e.Thm_RH1E6S05_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_042 : RS5.BandZeros ((24540530611 : ℝ) / 65536) ((24578577001 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24540530611 : ℝ) / 65536) ((24578577001 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_042 <;> assumption
