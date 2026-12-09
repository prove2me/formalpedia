-- Prove2me | solution 1 for RH1E6S17.part_049_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:25:53.452795+00:00
-- url     : https://prove2.me/submissions/1b189a99-a0e3-4780-8757-2d7c865c6699

import Definitions.hex_d9.hex_35.Def_RH1E6S17_D049_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0396 : RS5.BandZeros ((63993604189 : ℝ) / 65536) ((63997978963 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0396.s0 RH1E6S17_0396.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0396.s0 RH1E6S17_0396.rest = RH1E6S17_0396.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0396.s0 :: RH1E6S17_0396.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0396.s0.t = ((63993604189 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0396.s0]
  have e1 : RH1E6S17_0396.sL.t = ((63997978963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0396.sL]
  rw [e0, e1] at h
  exact h

theorem band_0397 : RS5.BandZeros ((63997978963 : ℝ) / 65536) ((64002353713 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0397.s0 RH1E6S17_0397.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0397.s0 RH1E6S17_0397.rest = RH1E6S17_0397.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0397.s0 :: RH1E6S17_0397.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0397.s0.t = ((63997978963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0397.s0]
  have e1 : RH1E6S17_0397.sL.t = ((64002353713 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0397.sL]
  rw [e0, e1] at h
  exact h

theorem part_049_2 : RS5.BandZeros ((63993604189 : ℝ) / 65536) ((64002353713 : ℝ) / 65536) 254 := by
  have g0 := band_0396
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0397
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63993604189 : ℝ) / 65536) ((64002353713 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_049_2 <;> assumption
