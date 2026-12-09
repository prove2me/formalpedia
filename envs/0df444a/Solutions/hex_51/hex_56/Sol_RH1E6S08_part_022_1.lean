-- Prove2me | solution 1 for RH1E6S08.part_022_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:57:23.848062+00:00
-- url     : https://prove2.me/submissions/7c12cf59-83dd-4023-8eab-21f24adad0fd

import Definitions.hex_41.hex_a6.Def_RH1E6S08_D022_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0178 : RS5.BandZeros ((33592010344 : ℝ) / 65536) ((33596630312 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0178.s0 RH1E6S08_0178.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0178.s0 RH1E6S08_0178.rest = RH1E6S08_0178.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0178.s0 :: RH1E6S08_0178.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0178.s0.t = ((33592010344 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0178.s0]
  have e1 : RH1E6S08_0178.sL.t = ((33596630312 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0178.sL]
  rw [e0, e1] at h
  exact h

theorem band_0179 : RS5.BandZeros ((33596630312 : ℝ) / 65536) ((33601255088 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0179.s0 RH1E6S08_0179.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0179.s0 RH1E6S08_0179.rest = RH1E6S08_0179.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0179.s0 :: RH1E6S08_0179.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0179.s0.t = ((33596630312 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0179.s0]
  have e1 : RH1E6S08_0179.sL.t = ((33601255088 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0179.sL]
  rw [e0, e1] at h
  exact h

theorem part_022_1 : RS5.BandZeros ((33592010344 : ℝ) / 65536) ((33601255088 : ℝ) / 65536) 254 := by
  have g0 := band_0178
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0179
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33592010344 : ℝ) / 65536) ((33601255088 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_022_1 <;> assumption
