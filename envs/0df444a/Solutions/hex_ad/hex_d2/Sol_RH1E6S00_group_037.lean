-- Prove2me | solution 1 for RH1E6S00.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:08:01.512077+00:00
-- url     : https://prove2.me/submissions/d7a97120-c4ec-4e72-ab91-0441cf29acdf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_93.hex_d8.Thm_RH1E6S00_part_037_0
import Theorems.hex_e8.hex_fe.Thm_RH1E6S00_part_037_1
import Theorems.hex_41.hex_a6.Thm_RH1E6S00_part_037_2
import Theorems.hex_73.hex_c2.Thm_RH1E6S00_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_037 : RS5.BandZeros ((8135245494 : ℝ) / 65536) ((8177541144 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8135245494 : ℝ) / 65536) ((8177541144 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_037 <;> assumption
