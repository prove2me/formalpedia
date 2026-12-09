-- Prove2me | solution 1 for RH1E6S16.part_044_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:43:01.613294+00:00
-- url     : https://prove2.me/submissions/23688687-1799-43cf-8bc4-65601f40e85e

import Definitions.hex_11.hex_f1.Def_RH1E6S16_D044_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0358 : RS5.BandZeros ((60557560898 : ℝ) / 65536) ((60561945684 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0358.s0 RH1E6S16_0358.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0358.s0 RH1E6S16_0358.rest = RH1E6S16_0358.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0358.s0 :: RH1E6S16_0358.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0358.s0.t = ((60557560898 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0358.s0]
  have e1 : RH1E6S16_0358.sL.t = ((60561945684 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0358.sL]
  rw [e0, e1] at h
  exact h

theorem band_0359 : RS5.BandZeros ((60561945684 : ℝ) / 65536) ((60566362897 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0359.s0 RH1E6S16_0359.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0359.s0 RH1E6S16_0359.rest = RH1E6S16_0359.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0359.s0 :: RH1E6S16_0359.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0359.s0.t = ((60561945684 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0359.s0]
  have e1 : RH1E6S16_0359.sL.t = ((60566362897 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0359.sL]
  rw [e0, e1] at h
  exact h

theorem part_044_3 : RS5.BandZeros ((60557560898 : ℝ) / 65536) ((60566362897 : ℝ) / 65536) 254 := by
  have g0 := band_0358
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0359
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60557560898 : ℝ) / 65536) ((60566362897 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_044_3 <;> assumption
