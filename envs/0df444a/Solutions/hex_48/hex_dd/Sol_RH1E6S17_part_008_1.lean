-- Prove2me | solution 1 for RH1E6S17.part_008_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:59:27.987425+00:00
-- url     : https://prove2.me/submissions/98e45dbb-713c-40db-9e2f-5edd1dc6be15

import Definitions.hex_9f.hex_59.Def_RH1E6S17_D008_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0066 : RS5.BandZeros ((62548549194 : ℝ) / 65536) ((62552932343 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0066.s0 RH1E6S17_0066.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0066.s0 RH1E6S17_0066.rest = RH1E6S17_0066.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0066.s0 :: RH1E6S17_0066.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0066.s0.t = ((62548549194 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0066.s0]
  have e1 : RH1E6S17_0066.sL.t = ((62552932343 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0066.sL]
  rw [e0, e1] at h
  exact h

theorem band_0067 : RS5.BandZeros ((62552932343 : ℝ) / 65536) ((62557306838 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0067.s0 RH1E6S17_0067.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0067.s0 RH1E6S17_0067.rest = RH1E6S17_0067.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0067.s0 :: RH1E6S17_0067.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0067.s0.t = ((62552932343 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0067.s0]
  have e1 : RH1E6S17_0067.sL.t = ((62557306838 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0067.sL]
  rw [e0, e1] at h
  exact h

theorem part_008_1 : RS5.BandZeros ((62548549194 : ℝ) / 65536) ((62557306838 : ℝ) / 65536) 254 := by
  have g0 := band_0066
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0067
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62548549194 : ℝ) / 65536) ((62557306838 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_008_1 <;> assumption
