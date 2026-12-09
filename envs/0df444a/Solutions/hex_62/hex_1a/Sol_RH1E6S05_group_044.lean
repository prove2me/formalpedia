-- Prove2me | solution 1 for RH1E6S05.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:19:20.499458+00:00
-- url     : https://prove2.me/submissions/5f8ec76c-29b1-4c1e-8f57-5455aa467de4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_90.hex_7b.Thm_RH1E6S05_part_044_0
import Theorems.hex_7c.hex_56.Thm_RH1E6S05_part_044_1
import Theorems.hex_96.hex_6a.Thm_RH1E6S05_part_044_2
import Theorems.hex_d2.hex_8e.Thm_RH1E6S05_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_044 : RS5.BandZeros ((24616618036 : ℝ) / 65536) ((24654644368 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24616618036 : ℝ) / 65536) ((24654644368 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_044 <;> assumption
