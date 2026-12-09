-- Prove2me | solution 1 for RH1E6S10.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:53:55.649931+00:00
-- url     : https://prove2.me/submissions/ac8c0d65-3c87-4263-8e7e-2be669454eac

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6b.hex_8c.Thm_RH1E6S10_part_008_0
import Theorems.hex_80.hex_7f.Thm_RH1E6S10_part_008_1
import Theorems.hex_79.hex_5f.Thm_RH1E6S10_part_008_2
import Theorems.hex_80.hex_66.Thm_RH1E6S10_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_008 : RS5.BandZeros ((39613396064 : ℝ) / 65536) ((39649864781 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39613396064 : ℝ) / 65536) ((39649864781 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_008 <;> assumption
