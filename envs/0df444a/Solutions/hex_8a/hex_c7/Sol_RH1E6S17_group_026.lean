-- Prove2me | solution 1 for RH1E6S17.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:12:05.29905+00:00
-- url     : https://prove2.me/submissions/b0c36895-89be-4ea3-9924-b24f6242dfc2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_36.hex_aa.Thm_RH1E6S17_part_026_0
import Theorems.hex_f8.hex_a6.Thm_RH1E6S17_part_026_1
import Theorems.hex_2f.hex_ce.Thm_RH1E6S17_part_026_2
import Theorems.hex_2e.hex_a7.Thm_RH1E6S17_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_026 : RS5.BandZeros ((63170699703 : ℝ) / 65536) ((63205752361 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63170699703 : ℝ) / 65536) ((63205752361 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_026 <;> assumption
