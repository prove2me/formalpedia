-- Prove2me | solution 1 for RH1E6S04.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:08:06.011753+00:00
-- url     : https://prove2.me/submissions/e7ad00c4-750d-407c-b42e-de343232daff

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1d.hex_e8.Thm_RH1E6S04_part_068_0
import Theorems.hex_64.hex_db.Thm_RH1E6S04_part_068_1
import Theorems.hex_ef.hex_5f.Thm_RH1E6S04_part_068_2
import Theorems.hex_97.hex_53.Thm_RH1E6S04_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_068 : RS5.BandZeros ((22285809663 : ℝ) / 65536) ((22324173270 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22285809663 : ℝ) / 65536) ((22324173270 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_068 <;> assumption
