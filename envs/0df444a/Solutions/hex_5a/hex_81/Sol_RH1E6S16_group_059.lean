-- Prove2me | solution 1 for RH1E6S16.group_059
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:53:30.998412+00:00
-- url     : https://prove2.me/submissions/bae307fc-a4d0-4a0a-88e1-ccec1247ca54

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4b.hex_6b.Thm_RH1E6S16_part_059_0
import Theorems.hex_db.hex_09.Thm_RH1E6S16_part_059_1
import Theorems.hex_0a.hex_f8.Thm_RH1E6S16_part_059_2
import Theorems.hex_0d.hex_45.Thm_RH1E6S16_part_059_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_059 : RS5.BandZeros ((61058428788 : ℝ) / 65536) ((61093559884 : ℝ) / 65536) 1016 := by
  have g0 := part_059_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_059_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_059_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_059_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61058428788 : ℝ) / 65536) ((61093559884 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_059 <;> assumption
