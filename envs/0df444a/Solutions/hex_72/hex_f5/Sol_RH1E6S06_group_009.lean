-- Prove2me | solution 1 for RH1E6S06.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:45:59.900539+00:00
-- url     : https://prove2.me/submissions/f975ecc7-6c3f-42d4-b535-35458e2622ce

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_23.hex_09.Thm_RH1E6S06_part_009_0
import Theorems.hex_7a.hex_f9.Thm_RH1E6S06_part_009_1
import Theorems.hex_da.hex_aa.Thm_RH1E6S06_part_009_2
import Theorems.hex_a6.hex_04.Thm_RH1E6S06_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_009 : RS5.BandZeros ((26554591682 : ℝ) / 65536) ((26592384423 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26554591682 : ℝ) / 65536) ((26592384423 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_009 <;> assumption
