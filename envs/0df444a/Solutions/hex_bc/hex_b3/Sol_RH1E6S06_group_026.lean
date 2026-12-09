-- Prove2me | solution 1 for RH1E6S06.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:27:10.242592+00:00
-- url     : https://prove2.me/submissions/1f261715-23b7-41cf-baee-8ad633e13be8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7a.hex_1a.Thm_RH1E6S06_part_026_0
import Theorems.hex_6a.hex_65.Thm_RH1E6S06_part_026_1
import Theorems.hex_7f.hex_84.Thm_RH1E6S06_part_026_2
import Theorems.hex_d2.hex_bf.Thm_RH1E6S06_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_026 : RS5.BandZeros ((27196135072 : ℝ) / 65536) ((27233841567 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27196135072 : ℝ) / 65536) ((27233841567 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_026 <;> assumption
