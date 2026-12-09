-- Prove2me | solution 1 for RH1E6S09.group_014
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:01:04.490191+00:00
-- url     : https://prove2.me/submissions/e5889ae2-b1ab-44b1-8afb-6c69efcd9662

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2f.hex_65.Thm_RH1E6S09_part_014_0
import Theorems.hex_12.hex_a0.Thm_RH1E6S09_part_014_1
import Theorems.hex_78.hex_71.Thm_RH1E6S09_part_014_2
import Theorems.hex_6c.hex_50.Thm_RH1E6S09_part_014_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_014 : RS5.BandZeros ((36559142150 : ℝ) / 65536) ((36595866359 : ℝ) / 65536) 1016 := by
  have g0 := part_014_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_014_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_014_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_014_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36559142150 : ℝ) / 65536) ((36595866359 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_014 <;> assumption
