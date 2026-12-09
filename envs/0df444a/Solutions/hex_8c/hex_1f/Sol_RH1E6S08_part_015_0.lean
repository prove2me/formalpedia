-- Prove2me | solution 1 for RH1E6S08.part_015_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:37:32.258574+00:00
-- url     : https://prove2.me/submissions/e03aa7b3-7911-4478-8cf1-6ee10f1ad41b

import Definitions.hex_d2.hex_4c.Def_RH1E6S08_D015_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0120 : RS5.BandZeros ((33323724988 : ℝ) / 65536) ((33328352700 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0120.s0 RH1E6S08_0120.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0120.s0 RH1E6S08_0120.rest = RH1E6S08_0120.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0120.s0 :: RH1E6S08_0120.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0120.s0.t = ((33323724988 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0120.s0]
  have e1 : RH1E6S08_0120.sL.t = ((33328352700 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0120.sL]
  rw [e0, e1] at h
  exact h

theorem band_0121 : RS5.BandZeros ((33328352700 : ℝ) / 65536) ((33332982556 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0121.s0 RH1E6S08_0121.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0121.s0 RH1E6S08_0121.rest = RH1E6S08_0121.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0121.s0 :: RH1E6S08_0121.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0121.s0.t = ((33328352700 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0121.s0]
  have e1 : RH1E6S08_0121.sL.t = ((33332982556 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0121.sL]
  rw [e0, e1] at h
  exact h

theorem part_015_0 : RS5.BandZeros ((33323724988 : ℝ) / 65536) ((33332982556 : ℝ) / 65536) 254 := by
  have g0 := band_0120
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0121
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33323724988 : ℝ) / 65536) ((33332982556 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_015_0 <;> assumption
