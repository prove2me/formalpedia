-- Prove2me | solution 1 for RH1E6S10.part_032_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:43:00.604046+00:00
-- url     : https://prove2.me/submissions/8c0f1c6c-3022-45e4-84d7-c1fb1e795a73

import Definitions.hex_eb.hex_69.Def_RH1E6S10_D032_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0258 : RS5.BandZeros ((40496728322 : ℝ) / 65536) ((40501286162 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0258.s0 RH1E6S10_0258.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0258.s0 RH1E6S10_0258.rest = RH1E6S10_0258.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0258.s0 :: RH1E6S10_0258.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0258.s0.t = ((40496728322 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0258.s0]
  have e1 : RH1E6S10_0258.sL.t = ((40501286162 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0258.sL]
  rw [e0, e1] at h
  exact h

theorem band_0259 : RS5.BandZeros ((40501286162 : ℝ) / 65536) ((40505852912 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0259.s0 RH1E6S10_0259.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0259.s0 RH1E6S10_0259.rest = RH1E6S10_0259.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0259.s0 :: RH1E6S10_0259.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0259.s0.t = ((40501286162 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0259.s0]
  have e1 : RH1E6S10_0259.sL.t = ((40505852912 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0259.sL]
  rw [e0, e1] at h
  exact h

theorem part_032_1 : RS5.BandZeros ((40496728322 : ℝ) / 65536) ((40505852912 : ℝ) / 65536) 254 := by
  have g0 := band_0258
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0259
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40496728322 : ℝ) / 65536) ((40505852912 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_032_1 <;> assumption
