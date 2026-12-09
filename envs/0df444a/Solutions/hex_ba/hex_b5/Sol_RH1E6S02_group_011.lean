-- Prove2me | solution 1 for RH1E6S02.group_011
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:39:16.842527+00:00
-- url     : https://prove2.me/submissions/a7b821b0-45de-4220-bc28-4f997b15d6c0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dd.hex_2b.Thm_RH1E6S02_part_011_0
import Theorems.hex_1c.hex_f0.Thm_RH1E6S02_part_011_1
import Theorems.hex_a7.hex_c1.Thm_RH1E6S02_part_011_2
import Theorems.hex_eb.hex_a0.Thm_RH1E6S02_part_011_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_011 : RS5.BandZeros ((13550367577 : ℝ) / 65536) ((13590570809 : ℝ) / 65536) 1016 := by
  have g0 := part_011_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_011_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_011_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_011_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13550367577 : ℝ) / 65536) ((13590570809 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_011 <;> assumption
