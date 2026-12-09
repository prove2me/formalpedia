-- Prove2me | solution 1 for RH1E6S09.group_083
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T16:20:35.569027+00:00
-- url     : https://prove2.me/submissions/0587de27-d6b4-4d87-b47d-b509d1241e5e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_64.hex_17.Thm_RH1E6S09_part_083_0
import Theorems.hex_5a.hex_e4.Thm_RH1E6S09_part_083_1
import Theorems.hex_5c.hex_dd.Thm_RH1E6S09_part_083_2
import Theorems.hex_32.hex_e6.Thm_RH1E6S09_part_083_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_083 : RS5.BandZeros ((39085193282 : ℝ) / 65536) ((39121710178 : ℝ) / 65536) 1016 := by
  have g0 := part_083_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_083_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_083_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_083_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((39085193282 : ℝ) / 65536) ((39121710178 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_083 <;> assumption
