-- Prove2me | solution 1 for RH1E6S00.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:13:32.068926+00:00
-- url     : https://prove2.me/submissions/fe60ae4b-d009-4136-a513-a32003958753

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3c.hex_c0.Thm_RH1E6S00_part_069_0
import Theorems.hex_f9.hex_ff.Thm_RH1E6S00_part_069_1
import Theorems.hex_c3.hex_ba.Thm_RH1E6S00_part_069_2
import Theorems.hex_7a.hex_1f.Thm_RH1E6S00_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_069 : RS5.BandZeros ((9478093744 : ℝ) / 65536) ((9519737628 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9478093744 : ℝ) / 65536) ((9519737628 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_069 <;> assumption
