-- Prove2me | solution 1 for RH1E6S16.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:29:46.713591+00:00
-- url     : https://prove2.me/submissions/39dab4fe-8270-47dc-9df6-f0e6eced2b52

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ac.hex_02.Thm_RH1E6S16_part_022_0
import Theorems.hex_4c.hex_fb.Thm_RH1E6S16_part_022_1
import Theorems.hex_bf.hex_f0.Thm_RH1E6S16_part_022_2
import Theorems.hex_02.hex_40.Thm_RH1E6S16_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_022 : RS5.BandZeros ((59757219751 : ℝ) / 65536) ((59792407125 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59757219751 : ℝ) / 65536) ((59792407125 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_022 <;> assumption
