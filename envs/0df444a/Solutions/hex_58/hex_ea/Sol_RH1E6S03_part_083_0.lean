-- Prove2me | solution 1 for RH1E6S03.part_083_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:21:06.398243+00:00
-- url     : https://prove2.me/submissions/8abdefde-7c76-48fa-870d-069051526398

import Definitions.hex_0e.hex_fe.Def_RH1E6S03_D083_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0664 : RS5.BandZeros ((19633946547 : ℝ) / 65536) ((19638810668 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0664.s0 RH1E6S03_0664.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0664.s0 RH1E6S03_0664.rest = RH1E6S03_0664.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0664.s0 :: RH1E6S03_0664.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0664.s0.t = ((19633946547 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0664.s0]
  have e1 : RH1E6S03_0664.sL.t = ((19638810668 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0664.sL]
  rw [e0, e1] at h
  exact h

theorem band_0665 : RS5.BandZeros ((19638810668 : ℝ) / 65536) ((19643655566 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0665.s0 RH1E6S03_0665.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0665.s0 RH1E6S03_0665.rest = RH1E6S03_0665.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0665.s0 :: RH1E6S03_0665.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0665.s0.t = ((19638810668 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0665.s0]
  have e1 : RH1E6S03_0665.sL.t = ((19643655566 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0665.sL]
  rw [e0, e1] at h
  exact h

theorem part_083_0 : RS5.BandZeros ((19633946547 : ℝ) / 65536) ((19643655566 : ℝ) / 65536) 254 := by
  have g0 := band_0664
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0665
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19633946547 : ℝ) / 65536) ((19643655566 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_083_0 <;> assumption
