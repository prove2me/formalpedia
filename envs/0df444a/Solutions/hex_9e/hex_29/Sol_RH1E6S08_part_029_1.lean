-- Prove2me | solution 1 for RH1E6S08.part_029_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:15:18.837194+00:00
-- url     : https://prove2.me/submissions/ba50e4c1-dae4-4ed3-a923-89e7c0228c7a

import Definitions.hex_57.hex_4c.Def_RH1E6S08_D029_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0234 : RS5.BandZeros ((33850869141 : ℝ) / 65536) ((33855507605 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0234.s0 RH1E6S08_0234.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0234.s0 RH1E6S08_0234.rest = RH1E6S08_0234.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0234.s0 :: RH1E6S08_0234.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0234.s0.t = ((33850869141 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0234.s0]
  have e1 : RH1E6S08_0234.sL.t = ((33855507605 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0234.sL]
  rw [e0, e1] at h
  exact h

theorem band_0235 : RS5.BandZeros ((33855507605 : ℝ) / 65536) ((33860122049 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0235.s0 RH1E6S08_0235.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0235.s0 RH1E6S08_0235.rest = RH1E6S08_0235.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0235.s0 :: RH1E6S08_0235.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0235.s0.t = ((33855507605 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0235.s0]
  have e1 : RH1E6S08_0235.sL.t = ((33860122049 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0235.sL]
  rw [e0, e1] at h
  exact h

theorem part_029_1 : RS5.BandZeros ((33850869141 : ℝ) / 65536) ((33860122049 : ℝ) / 65536) 254 := by
  have g0 := band_0234
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0235
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33850869141 : ℝ) / 65536) ((33860122049 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_029_1 <;> assumption
