-- Prove2me | solution 1 for RH1E6S12.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:50:22.60366+00:00
-- url     : https://prove2.me/submissions/30b0b843-3e41-48b3-aa9f-5ea09261c8ed

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_95.hex_8b.Thm_RH1E6S12_part_044_0
import Theorems.hex_1a.hex_64.Thm_RH1E6S12_part_044_1
import Theorems.hex_f0.hex_ab.Thm_RH1E6S12_part_044_2
import Theorems.hex_f7.hex_d6.Thm_RH1E6S12_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_044 : RS5.BandZeros ((47456922627 : ℝ) / 65536) ((47492834059 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47456922627 : ℝ) / 65536) ((47492834059 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_044 <;> assumption
