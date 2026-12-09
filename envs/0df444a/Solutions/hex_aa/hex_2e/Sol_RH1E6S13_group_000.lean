-- Prove2me | solution 1 for RH1E6S13.group_000
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T18:00:09.286655+00:00
-- url     : https://prove2.me/submissions/01686535-61a9-4ce9-ade2-b3768ea2ba97

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a8.hex_77.Thm_RH1E6S13_part_000_0
import Theorems.hex_60.hex_3c.Thm_RH1E6S13_part_000_1
import Theorems.hex_7b.hex_17.Thm_RH1E6S13_part_000_2
import Theorems.hex_ca.hex_45.Thm_RH1E6S13_part_000_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_000 : RS5.BandZeros ((49152000000 : ℝ) / 65536) ((49187793070 : ℝ) / 65536) 1016 := by
  have g0 := part_000_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_000_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_000_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_000_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49152000000 : ℝ) / 65536) ((49187793070 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_000 <;> assumption
