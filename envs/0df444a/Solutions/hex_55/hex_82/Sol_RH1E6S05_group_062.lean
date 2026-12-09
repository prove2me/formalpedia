-- Prove2me | solution 1 for RH1E6S05.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:50:55.760902+00:00
-- url     : https://prove2.me/submissions/edb71bc7-666a-463d-a140-8a8bf357ba74

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_db.hex_b7.Thm_RH1E6S05_part_062_0
import Theorems.hex_de.hex_62.Thm_RH1E6S05_part_062_1
import Theorems.hex_ca.hex_c2.Thm_RH1E6S05_part_062_2
import Theorems.hex_29.hex_3e.Thm_RH1E6S05_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_062 : RS5.BandZeros ((25300443492 : ℝ) / 65536) ((25338394081 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25300443492 : ℝ) / 65536) ((25338394081 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_062 <;> assumption
