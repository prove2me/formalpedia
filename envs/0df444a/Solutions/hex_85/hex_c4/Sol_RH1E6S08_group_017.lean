-- Prove2me | solution 1 for RH1E6S08.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:54:34.243554+00:00
-- url     : https://prove2.me/submissions/b21cdb62-86d9-4294-ab12-02f1cc8c23fd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_40.Thm_RH1E6S08_part_017_0
import Theorems.hex_6c.hex_aa.Thm_RH1E6S08_part_017_1
import Theorems.hex_87.hex_ee.Thm_RH1E6S08_part_017_2
import Theorems.hex_53.hex_9e.Thm_RH1E6S08_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_017 : RS5.BandZeros ((33397745163 : ℝ) / 65536) ((33434765923 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33397745163 : ℝ) / 65536) ((33434765923 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_017 <;> assumption
