-- Prove2me | solution 1 for RH1E6S11.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:38:29.86831+00:00
-- url     : https://prove2.me/submissions/bef81a10-8ae0-4a11-ad00-19e940a4ed65

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d8.hex_0d.Thm_RH1E6S11_part_071_0
import Theorems.hex_74.hex_ca.Thm_RH1E6S11_part_071_1
import Theorems.hex_98.hex_31.Thm_RH1E6S11_part_071_2
import Theorems.hex_7b.hex_38.Thm_RH1E6S11_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_071 : RS5.BandZeros ((45164284065 : ℝ) / 65536) ((45200349765 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45164284065 : ℝ) / 65536) ((45200349765 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_071 <;> assumption
