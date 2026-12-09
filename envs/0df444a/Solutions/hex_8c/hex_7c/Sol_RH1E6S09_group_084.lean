-- Prove2me | solution 1 for RH1E6S09.group_084
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T16:24:18.898257+00:00
-- url     : https://prove2.me/submissions/28d202b4-92c7-4b93-aa24-859bac8de9c8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3a.hex_56.Thm_RH1E6S09_part_084_0
import Theorems.hex_4d.hex_19.Thm_RH1E6S09_part_084_1
import Theorems.hex_ff.hex_09.Thm_RH1E6S09_part_084_2
import Theorems.hex_87.hex_dd.Thm_RH1E6S09_part_084_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_084 : RS5.BandZeros ((39121710178 : ℝ) / 65536) ((39158193792 : ℝ) / 65536) 1016 := by
  have g0 := part_084_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_084_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_084_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_084_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((39121710178 : ℝ) / 65536) ((39158193792 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_084 <;> assumption
