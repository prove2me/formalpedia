-- Prove2me | solution 1 for RH1E6S14.part_016_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:23:46.546153+00:00
-- url     : https://prove2.me/submissions/2e119cdc-6ea1-4ceb-8f3d-ee375e9da466

import Definitions.hex_d3.hex_0b.Def_RH1E6S14_D016_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0134 : RS5.BandZeros ((53024674248 : ℝ) / 65536) ((53029116105 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0134.s0 RH1E6S14_0134.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0134.s0 RH1E6S14_0134.rest = RH1E6S14_0134.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0134.s0 :: RH1E6S14_0134.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0134.s0.t = ((53024674248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0134.s0]
  have e1 : RH1E6S14_0134.sL.t = ((53029116105 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0134.sL]
  rw [e0, e1] at h
  exact h

theorem band_0135 : RS5.BandZeros ((53029116105 : ℝ) / 65536) ((53033567098 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0135.s0 RH1E6S14_0135.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0135.s0 RH1E6S14_0135.rest = RH1E6S14_0135.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0135.s0 :: RH1E6S14_0135.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0135.s0.t = ((53029116105 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0135.s0]
  have e1 : RH1E6S14_0135.sL.t = ((53033567098 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0135.sL]
  rw [e0, e1] at h
  exact h

theorem part_016_3 : RS5.BandZeros ((53024674248 : ℝ) / 65536) ((53033567098 : ℝ) / 65536) 254 := by
  have g0 := band_0134
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0135
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53024674248 : ℝ) / 65536) ((53033567098 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_016_3 <;> assumption
