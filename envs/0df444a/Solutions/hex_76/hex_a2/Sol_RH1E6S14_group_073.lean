-- Prove2me | solution 1 for RH1E6S14.group_073
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:55:54.908219+00:00
-- url     : https://prove2.me/submissions/c69f1d99-d4f1-4c84-8a4d-7e1f55232eea

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_30.hex_80.Thm_RH1E6S14_part_073_0
import Theorems.hex_e7.hex_48.Thm_RH1E6S14_part_073_1
import Theorems.hex_bd.hex_ec.Thm_RH1E6S14_part_073_2
import Theorems.hex_bf.hex_b2.Thm_RH1E6S14_part_073_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_073 : RS5.BandZeros ((55021631191 : ℝ) / 65536) ((55057066835 : ℝ) / 65536) 1016 := by
  have g0 := part_073_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_073_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_073_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_073_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55021631191 : ℝ) / 65536) ((55057066835 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_073 <;> assumption
