-- Prove2me | solution 1 for RH1E6S06.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:32:44.549972+00:00
-- url     : https://prove2.me/submissions/9931f9de-ed02-4c40-918c-1eb6fe42b3dd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0e.hex_d1.Thm_RH1E6S06_part_004_0
import Theorems.hex_a9.hex_9b.Thm_RH1E6S06_part_004_1
import Theorems.hex_1e.hex_86.Thm_RH1E6S06_part_004_2
import Theorems.hex_db.hex_fe.Thm_RH1E6S06_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_004 : RS5.BandZeros ((26365656292 : ℝ) / 65536) ((26403455062 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26365656292 : ℝ) / 65536) ((26403455062 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_004 <;> assumption
