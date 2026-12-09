-- Prove2me | solution 1 for RH1E6S00.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:18:14.230407+00:00
-- url     : https://prove2.me/submissions/a37f3d5c-8e5d-46ff-8d41-7d27ec240459

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_05.hex_55.Thm_RH1E6S00_part_071_0
import Theorems.hex_32.hex_e0.Thm_RH1E6S00_part_071_1
import Theorems.hex_57.hex_53.Thm_RH1E6S00_part_071_2
import Theorems.hex_77.hex_12.Thm_RH1E6S00_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_071 : RS5.BandZeros ((9561342909 : ℝ) / 65536) ((9602960897 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9561342909 : ℝ) / 65536) ((9602960897 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_071 <;> assumption
