-- Prove2me | solution 1 for RH1E6S17.part_004_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:47:02.684809+00:00
-- url     : https://prove2.me/submissions/fba1f2f9-2ab1-4ac3-abf2-f81cb9007e37

import Definitions.hex_d7.hex_37.Def_RH1E6S17_D004_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0038 : RS5.BandZeros ((62425810560 : ℝ) / 65536) ((62430194430 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0038.s0 RH1E6S17_0038.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0038.s0 RH1E6S17_0038.rest = RH1E6S17_0038.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0038.s0 :: RH1E6S17_0038.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0038.s0.t = ((62425810560 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0038.s0]
  have e1 : RH1E6S17_0038.sL.t = ((62430194430 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0038.sL]
  rw [e0, e1] at h
  exact h

theorem band_0039 : RS5.BandZeros ((62430194430 : ℝ) / 65536) ((62434586905 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0039.s0 RH1E6S17_0039.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0039.s0 RH1E6S17_0039.rest = RH1E6S17_0039.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0039.s0 :: RH1E6S17_0039.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0039.s0.t = ((62430194430 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0039.s0]
  have e1 : RH1E6S17_0039.sL.t = ((62434586905 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0039.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_3 : RS5.BandZeros ((62425810560 : ℝ) / 65536) ((62434586905 : ℝ) / 65536) 254 := by
  have g0 := band_0038
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0039
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62425810560 : ℝ) / 65536) ((62434586905 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_004_3 <;> assumption
