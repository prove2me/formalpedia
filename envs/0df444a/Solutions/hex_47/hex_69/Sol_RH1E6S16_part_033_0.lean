-- Prove2me | solution 1 for RH1E6S16.part_033_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:57:11.300884+00:00
-- url     : https://prove2.me/submissions/ac6031c7-1ac3-4006-bfc1-f8f8cf9be983

import Definitions.hex_de.hex_57.Def_RH1E6S16_D033_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0264 : RS5.BandZeros ((60144301290 : ℝ) / 65536) ((60148711041 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0264.s0 RH1E6S16_0264.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0264.s0 RH1E6S16_0264.rest = RH1E6S16_0264.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0264.s0 :: RH1E6S16_0264.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0264.s0.t = ((60144301290 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0264.s0]
  have e1 : RH1E6S16_0264.sL.t = ((60148711041 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0264.sL]
  rw [e0, e1] at h
  exact h

theorem band_0265 : RS5.BandZeros ((60148711041 : ℝ) / 65536) ((60153100328 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0265.s0 RH1E6S16_0265.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0265.s0 RH1E6S16_0265.rest = RH1E6S16_0265.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0265.s0 :: RH1E6S16_0265.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0265.s0.t = ((60148711041 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0265.s0]
  have e1 : RH1E6S16_0265.sL.t = ((60153100328 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0265.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_0 : RS5.BandZeros ((60144301290 : ℝ) / 65536) ((60153100328 : ℝ) / 65536) 254 := by
  have g0 := band_0264
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0265
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60144301290 : ℝ) / 65536) ((60153100328 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_033_0 <;> assumption
