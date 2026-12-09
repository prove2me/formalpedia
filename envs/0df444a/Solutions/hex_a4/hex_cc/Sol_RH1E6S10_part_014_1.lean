-- Prove2me | solution 1 for RH1E6S10.part_014_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T18:22:23.587938+00:00
-- url     : https://prove2.me/submissions/1dc91f99-4adc-4c51-83ae-b96d3750d83e

import Definitions.hex_c6.hex_f0.Def_RH1E6S10_D014_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0114 : RS5.BandZeros ((39841248524 : ℝ) / 65536) ((39845785941 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0114.s0 RH1E6S10_0114.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0114.s0 RH1E6S10_0114.rest = RH1E6S10_0114.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0114.s0 :: RH1E6S10_0114.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0114.s0.t = ((39841248524 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0114.s0]
  have e1 : RH1E6S10_0114.sL.t = ((39845785941 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0114.sL]
  rw [e0, e1] at h
  exact h

theorem band_0115 : RS5.BandZeros ((39845785941 : ℝ) / 65536) ((39850341247 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0115.s0 RH1E6S10_0115.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0115.s0 RH1E6S10_0115.rest = RH1E6S10_0115.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0115.s0 :: RH1E6S10_0115.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0115.s0.t = ((39845785941 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0115.s0]
  have e1 : RH1E6S10_0115.sL.t = ((39850341247 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0115.sL]
  rw [e0, e1] at h
  exact h

theorem part_014_1 : RS5.BandZeros ((39841248524 : ℝ) / 65536) ((39850341247 : ℝ) / 65536) 254 := by
  have g0 := band_0114
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0115
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39841248524 : ℝ) / 65536) ((39850341247 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_014_1 <;> assumption
