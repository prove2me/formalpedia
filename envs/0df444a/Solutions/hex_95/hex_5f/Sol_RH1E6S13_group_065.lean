-- Prove2me | solution 1 for RH1E6S13.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:56:25.719345+00:00
-- url     : https://prove2.me/submissions/97711c5a-b55c-4902-9f91-4163947a589f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a0.hex_7a.Thm_RH1E6S13_part_065_0
import Theorems.hex_aa.hex_db.Thm_RH1E6S13_part_065_1
import Theorems.hex_ee.hex_d8.Thm_RH1E6S13_part_065_2
import Theorems.hex_81.hex_41.Thm_RH1E6S13_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_065 : RS5.BandZeros ((51473634590 : ℝ) / 65536) ((51509272308 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51473634590 : ℝ) / 65536) ((51509272308 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_065 <;> assumption
