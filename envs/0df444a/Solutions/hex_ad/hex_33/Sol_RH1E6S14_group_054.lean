-- Prove2me | solution 1 for RH1E6S14.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:49:59.002688+00:00
-- url     : https://prove2.me/submissions/255d6bdb-1607-4a1c-83f2-ffa065fa002d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f5.hex_7e.Thm_RH1E6S14_part_054_0
import Theorems.hex_4d.hex_3b.Thm_RH1E6S14_part_054_1
import Theorems.hex_f8.hex_e7.Thm_RH1E6S14_part_054_2
import Theorems.hex_dc.hex_db.Thm_RH1E6S14_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_054 : RS5.BandZeros ((54347802004 : ℝ) / 65536) ((54383310478 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54347802004 : ℝ) / 65536) ((54383310478 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_054 <;> assumption
