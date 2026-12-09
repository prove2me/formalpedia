-- Prove2me | solution 1 for RH1E6S06.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:29:39.503598+00:00
-- url     : https://prove2.me/submissions/2fcd72fb-b7ac-4ff1-8f2d-874547c06fcb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d9.hex_7e.Thm_RH1E6S06_part_065_0
import Theorems.hex_11.hex_be.Thm_RH1E6S06_part_065_1
import Theorems.hex_2c.hex_f2.Thm_RH1E6S06_part_065_2
import Theorems.hex_23.hex_56.Thm_RH1E6S06_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_065 : RS5.BandZeros ((28662810504 : ℝ) / 65536) ((28700332443 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28662810504 : ℝ) / 65536) ((28700332443 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_065 <;> assumption
