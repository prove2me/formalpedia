-- Prove2me | solution 1 for RH1E6S15.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:14:56.460406+00:00
-- url     : https://prove2.me/submissions/bfc93230-3d14-414c-ba24-f78f3c04c812

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dc.hex_4a.Thm_RH1E6S15_part_081_0
import Theorems.hex_0b.hex_fe.Thm_RH1E6S15_part_081_1
import Theorems.hex_41.hex_90.Thm_RH1E6S15_part_081_2
import Theorems.hex_75.hex_6b.Thm_RH1E6S15_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_081 : RS5.BandZeros ((58567571574 : ℝ) / 65536) ((58602854873 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58567571574 : ℝ) / 65536) ((58602854873 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_081 <;> assumption
