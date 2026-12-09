-- Prove2me | solution 1 for RH1E6S09.group_077
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:20:42.691025+00:00
-- url     : https://prove2.me/submissions/b158e80b-3872-480b-b772-e5047d330bda

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_50.hex_44.Thm_RH1E6S09_part_077_0
import Theorems.hex_e8.hex_cd.Thm_RH1E6S09_part_077_1
import Theorems.hex_77.hex_fd.Thm_RH1E6S09_part_077_2
import Theorems.hex_80.hex_d7.Thm_RH1E6S09_part_077_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_077 : RS5.BandZeros ((38866121402 : ℝ) / 65536) ((38902642108 : ℝ) / 65536) 1016 := by
  have g0 := part_077_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_077_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_077_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_077_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38866121402 : ℝ) / 65536) ((38902642108 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_077 <;> assumption
