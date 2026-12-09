-- Prove2me | solution 1 for RH1E6S09.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:50:29.662886+00:00
-- url     : https://prove2.me/submissions/ed3051ab-f83f-4998-bfa9-c615db835a80

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9d.hex_db.Thm_RH1E6S09_part_054_0
import Theorems.hex_87.hex_17.Thm_RH1E6S09_part_054_1
import Theorems.hex_7e.hex_c0.Thm_RH1E6S09_part_054_2
import Theorems.hex_b4.hex_63.Thm_RH1E6S09_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_054 : RS5.BandZeros ((38025321353 : ℝ) / 65536) ((38061903720 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38025321353 : ℝ) / 65536) ((38061903720 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_054 <;> assumption
