-- Prove2me | solution 1 for RH1E6S14.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:14:04.881048+00:00
-- url     : https://prove2.me/submissions/6f6e6af9-6f03-4754-8dfa-eb9f9e7c82bf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_72.hex_1e.Thm_RH1E6S14_part_042_0
import Theorems.hex_c6.hex_8f.Thm_RH1E6S14_part_042_1
import Theorems.hex_be.hex_da.Thm_RH1E6S14_part_042_2
import Theorems.hex_6b.hex_6b.Thm_RH1E6S14_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_042 : RS5.BandZeros ((53921857703 : ℝ) / 65536) ((53957366863 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53921857703 : ℝ) / 65536) ((53957366863 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_042 <;> assumption
