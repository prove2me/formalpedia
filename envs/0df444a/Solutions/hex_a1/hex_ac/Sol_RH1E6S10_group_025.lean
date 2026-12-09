-- Prove2me | solution 1 for RH1E6S10.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:54:49.150631+00:00
-- url     : https://prove2.me/submissions/b2404ccf-70e8-4053-8882-9c22d1194bb3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_56.hex_90.Thm_RH1E6S10_part_025_0
import Theorems.hex_e1.hex_82.Thm_RH1E6S10_part_025_1
import Theorems.hex_95.hex_7e.Thm_RH1E6S10_part_025_2
import Theorems.hex_ca.hex_74.Thm_RH1E6S10_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_025 : RS5.BandZeros ((40232816709 : ℝ) / 65536) ((40269227245 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40232816709 : ℝ) / 65536) ((40269227245 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_025 <;> assumption
