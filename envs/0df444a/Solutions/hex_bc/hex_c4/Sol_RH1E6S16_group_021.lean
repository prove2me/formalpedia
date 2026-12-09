-- Prove2me | solution 1 for RH1E6S16.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:29:44.746257+00:00
-- url     : https://prove2.me/submissions/755f02ca-3851-4801-8bb0-2f8e96d6632e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_47.hex_9d.Thm_RH1E6S16_part_021_0
import Theorems.hex_31.hex_54.Thm_RH1E6S16_part_021_1
import Theorems.hex_64.hex_6b.Thm_RH1E6S16_part_021_2
import Theorems.hex_7f.hex_40.Thm_RH1E6S16_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_021 : RS5.BandZeros ((59722011993 : ℝ) / 65536) ((59757219751 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59722011993 : ℝ) / 65536) ((59757219751 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_021 <;> assumption
