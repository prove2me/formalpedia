-- Prove2me | solution 1 for RH1E6S11.group_014
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:54:17.588174+00:00
-- url     : https://prove2.me/submissions/632f2bc9-0293-4d47-b517-7b9c1c9444fa

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ee.hex_36.Thm_RH1E6S11_part_014_0
import Theorems.hex_00.hex_2e.Thm_RH1E6S11_part_014_1
import Theorems.hex_40.hex_73.Thm_RH1E6S11_part_014_2
import Theorems.hex_42.hex_11.Thm_RH1E6S11_part_014_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_014 : RS5.BandZeros ((43105373004 : ℝ) / 65536) ((43141575315 : ℝ) / 65536) 1016 := by
  have g0 := part_014_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_014_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_014_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_014_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43105373004 : ℝ) / 65536) ((43141575315 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_014 <;> assumption
