-- Prove2me | solution 1 for RH1E6S06.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:57:04.232014+00:00
-- url     : https://prove2.me/submissions/b06b8010-20d6-4c39-af1c-662e5d5f3ee4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_7f.Thm_RH1E6S06_part_068_0
import Theorems.hex_bc.hex_52.Thm_RH1E6S06_part_068_1
import Theorems.hex_29.hex_b1.Thm_RH1E6S06_part_068_2
import Theorems.hex_84.hex_1e.Thm_RH1E6S06_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_068 : RS5.BandZeros ((28775351134 : ℝ) / 65536) ((28812863885 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28775351134 : ℝ) / 65536) ((28812863885 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_068 <;> assumption
