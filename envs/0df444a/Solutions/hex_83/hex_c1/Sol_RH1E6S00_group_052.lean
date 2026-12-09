-- Prove2me | solution 1 for RH1E6S00.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:40:44.476171+00:00
-- url     : https://prove2.me/submissions/9e375421-617f-4c5e-be25-688dbf0ca60a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_76.hex_2c.Thm_RH1E6S00_part_052_0
import Theorems.hex_57.hex_85.Thm_RH1E6S00_part_052_1
import Theorems.hex_62.hex_78.Thm_RH1E6S00_part_052_2
import Theorems.hex_2e.hex_3d.Thm_RH1E6S00_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_052 : RS5.BandZeros ((8767291039 : ℝ) / 65536) ((8809228794 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8767291039 : ℝ) / 65536) ((8809228794 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_052 <;> assumption
