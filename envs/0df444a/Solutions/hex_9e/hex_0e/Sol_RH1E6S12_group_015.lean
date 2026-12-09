-- Prove2me | solution 1 for RH1E6S12.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:19:59.463805+00:00
-- url     : https://prove2.me/submissions/47c3bdab-771f-4f49-a182-57cc6b163863

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d1.hex_fc.Thm_RH1E6S12_part_015_0
import Theorems.hex_6c.hex_d1.Thm_RH1E6S12_part_015_1
import Theorems.hex_72.hex_72.Thm_RH1E6S12_part_015_2
import Theorems.hex_21.hex_40.Thm_RH1E6S12_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_015 : RS5.BandZeros ((46414948764 : ℝ) / 65536) ((46450928567 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46414948764 : ℝ) / 65536) ((46450928567 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_015 <;> assumption
