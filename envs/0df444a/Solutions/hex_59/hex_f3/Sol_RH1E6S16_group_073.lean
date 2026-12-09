-- Prove2me | solution 1 for RH1E6S16.group_073
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:37:20.638371+00:00
-- url     : https://prove2.me/submissions/e3dcd58f-8280-4af0-991e-80bcb9a0b553

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cf.hex_83.Thm_RH1E6S16_part_073_0
import Theorems.hex_aa.hex_f3.Thm_RH1E6S16_part_073_1
import Theorems.hex_45.hex_7a.Thm_RH1E6S16_part_073_2
import Theorems.hex_f6.hex_89.Thm_RH1E6S16_part_073_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_073 : RS5.BandZeros ((61550178224 : ℝ) / 65536) ((61585293942 : ℝ) / 65536) 1016 := by
  have g0 := part_073_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_073_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_073_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_073_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61550178224 : ℝ) / 65536) ((61585293942 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_073 <;> assumption
