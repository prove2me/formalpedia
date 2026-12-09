-- Prove2me | solution 1 for RH1E6S15.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T10:14:35.586282+00:00
-- url     : https://prove2.me/submissions/97a29d42-dbda-44a6-8b07-9dc04b982e74

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bd.hex_09.Thm_RH1E6S15_part_037_0
import Theorems.hex_57.hex_f8.Thm_RH1E6S15_part_037_1
import Theorems.hex_a4.hex_5c.Thm_RH1E6S15_part_037_2
import Theorems.hex_64.hex_63.Thm_RH1E6S15_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_037 : RS5.BandZeros ((57014430863 : ℝ) / 65536) ((57049758949 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57014430863 : ℝ) / 65536) ((57049758949 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_037 <;> assumption
