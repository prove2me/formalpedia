-- Prove2me | solution 1 for RH1E6S09.part_018_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:01:10.641857+00:00
-- url     : https://prove2.me/submissions/293b2c4f-2ab7-416e-ad99-b76a9b0722f0

import Definitions.hex_51.hex_d8.Def_RH1E6S09_D018_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0148 : RS5.BandZeros ((36724345707 : ℝ) / 65536) ((36728938402 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0148.s0 RH1E6S09_0148.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0148.s0 RH1E6S09_0148.rest = RH1E6S09_0148.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0148.s0 :: RH1E6S09_0148.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0148.s0.t = ((36724345707 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0148.s0]
  have e1 : RH1E6S09_0148.sL.t = ((36728938402 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0148.sL]
  rw [e0, e1] at h
  exact h

theorem band_0149 : RS5.BandZeros ((36728938402 : ℝ) / 65536) ((36733526799 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0149.s0 RH1E6S09_0149.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0149.s0 RH1E6S09_0149.rest = RH1E6S09_0149.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0149.s0 :: RH1E6S09_0149.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0149.s0.t = ((36728938402 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0149.s0]
  have e1 : RH1E6S09_0149.sL.t = ((36733526799 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0149.sL]
  rw [e0, e1] at h
  exact h

theorem part_018_2 : RS5.BandZeros ((36724345707 : ℝ) / 65536) ((36733526799 : ℝ) / 65536) 254 := by
  have g0 := band_0148
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0149
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36724345707 : ℝ) / 65536) ((36733526799 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_018_2 <;> assumption
