-- Prove2me | solution 1 for RH1E6S08.part_011_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:28:34.133716+00:00
-- url     : https://prove2.me/submissions/bfd71769-fb01-4dc7-9ccc-e36e5c9c0c56

import Definitions.hex_0b.hex_ba.Def_RH1E6S08_D011_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0090 : RS5.BandZeros ((33184873838 : ℝ) / 65536) ((33189513165 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0090.s0 RH1E6S08_0090.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0090.s0 RH1E6S08_0090.rest = RH1E6S08_0090.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0090.s0 :: RH1E6S08_0090.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0090.s0.t = ((33184873838 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0090.s0]
  have e1 : RH1E6S08_0090.sL.t = ((33189513165 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0090.sL]
  rw [e0, e1] at h
  exact h

theorem band_0091 : RS5.BandZeros ((33189513165 : ℝ) / 65536) ((33194134581 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0091.s0 RH1E6S08_0091.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0091.s0 RH1E6S08_0091.rest = RH1E6S08_0091.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0091.s0 :: RH1E6S08_0091.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0091.s0.t = ((33189513165 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0091.s0]
  have e1 : RH1E6S08_0091.sL.t = ((33194134581 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0091.sL]
  rw [e0, e1] at h
  exact h

theorem part_011_1 : RS5.BandZeros ((33184873838 : ℝ) / 65536) ((33194134581 : ℝ) / 65536) 254 := by
  have g0 := band_0090
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0091
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33184873838 : ℝ) / 65536) ((33194134581 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_011_1 <;> assumption
