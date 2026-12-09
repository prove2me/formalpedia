-- Prove2me | solution 1 for RH1E6S11.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:14:02.031677+00:00
-- url     : https://prove2.me/submissions/960b9f89-49c6-4838-a1e9-b4f694199b04

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b3.hex_90.Thm_RH1E6S11_part_021_0
import Theorems.hex_9e.hex_09.Thm_RH1E6S11_part_021_1
import Theorems.hex_38.hex_41.Thm_RH1E6S11_part_021_2
import Theorems.hex_ff.hex_83.Thm_RH1E6S11_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_021 : RS5.BandZeros ((43358680678 : ℝ) / 65536) ((43394864655 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43358680678 : ℝ) / 65536) ((43394864655 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_021 <;> assumption
