-- Prove2me | solution 1 for RH1E6S09.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:53:39.013441+00:00
-- url     : https://prove2.me/submissions/97b5b420-aca5-4842-b151-047c566f17e2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_09.hex_64.Thm_RH1E6S09_part_033_0
import Theorems.hex_bc.hex_8b.Thm_RH1E6S09_part_033_1
import Theorems.hex_70.hex_65.Thm_RH1E6S09_part_033_2
import Theorems.hex_ab.hex_b6.Thm_RH1E6S09_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_033 : RS5.BandZeros ((37256218583 : ℝ) / 65536) ((37292863686 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37256218583 : ℝ) / 65536) ((37292863686 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_033 <;> assumption
