-- Prove2me | solution 1 for RH1E6S13.group_047
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:40:53.660799+00:00
-- url     : https://prove2.me/submissions/cc834865-dd26-4aa4-8008-a204e12244fe

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d6.hex_97.Thm_RH1E6S13_part_047_0
import Theorems.hex_ce.hex_a5.Thm_RH1E6S13_part_047_1
import Theorems.hex_16.hex_08.Thm_RH1E6S13_part_047_2
import Theorems.hex_26.hex_a3.Thm_RH1E6S13_part_047_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_047 : RS5.BandZeros ((50831627515 : ℝ) / 65536) ((50867294590 : ℝ) / 65536) 1016 := by
  have g0 := part_047_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_047_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_047_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_047_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50831627515 : ℝ) / 65536) ((50867294590 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_047 <;> assumption
