-- Prove2me | solution 1 for RH1E6S16.group_077
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:53:21.66505+00:00
-- url     : https://prove2.me/submissions/2b0b9b7f-1fe5-4c13-a60c-5e6338169aea

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_00.hex_36.Thm_RH1E6S16_part_077_0
import Theorems.hex_d6.hex_6c.Thm_RH1E6S16_part_077_1
import Theorems.hex_d0.hex_8f.Thm_RH1E6S16_part_077_2
import Theorems.hex_64.hex_97.Thm_RH1E6S16_part_077_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_077 : RS5.BandZeros ((61690618227 : ℝ) / 65536) ((61725714557 : ℝ) / 65536) 1016 := by
  have g0 := part_077_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_077_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_077_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_077_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61690618227 : ℝ) / 65536) ((61725714557 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_077 <;> assumption
