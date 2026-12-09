-- Prove2me | solution 1 for RH1E6S11.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:58:43.905037+00:00
-- url     : https://prove2.me/submissions/0119105f-0bde-481c-b603-701d30bcfb9d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_54.hex_a7.Thm_RH1E6S11_part_079_0
import Theorems.hex_89.hex_db.Thm_RH1E6S11_part_079_1
import Theorems.hex_bb.hex_bb.Thm_RH1E6S11_part_079_2
import Theorems.hex_b8.hex_f8.Thm_RH1E6S11_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_079 : RS5.BandZeros ((45452616262 : ℝ) / 65536) ((45488635610 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45452616262 : ℝ) / 65536) ((45488635610 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_079 <;> assumption
