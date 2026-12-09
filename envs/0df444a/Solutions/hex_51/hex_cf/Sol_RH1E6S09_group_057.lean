-- Prove2me | solution 1 for RH1E6S09.group_057
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:16:31.416355+00:00
-- url     : https://prove2.me/submissions/d247e7b5-f6eb-4f2d-b9b0-701f537cbcea

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9d.hex_87.Thm_RH1E6S09_part_057_0
import Theorems.hex_b2.hex_2d.Thm_RH1E6S09_part_057_1
import Theorems.hex_78.hex_05.Thm_RH1E6S09_part_057_2
import Theorems.hex_33.hex_e0.Thm_RH1E6S09_part_057_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_057 : RS5.BandZeros ((38135083577 : ℝ) / 65536) ((38171655643 : ℝ) / 65536) 1016 := by
  have g0 := part_057_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_057_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_057_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_057_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38135083577 : ℝ) / 65536) ((38171655643 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_057 <;> assumption
