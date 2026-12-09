-- Prove2me | solution 1 for RH1E6S15.part_031_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:41:53.498635+00:00
-- url     : https://prove2.me/submissions/d8d98e7c-9b19-40d3-acd7-403365d85593

import Definitions.hex_38.hex_31.Def_RH1E6S15_D031_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0248 : RS5.BandZeros ((56802359353 : ℝ) / 65536) ((56806752096 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0248.s0 RH1E6S15_0248.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0248.s0 RH1E6S15_0248.rest = RH1E6S15_0248.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0248.s0 :: RH1E6S15_0248.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0248.s0.t = ((56802359353 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0248.s0]
  have e1 : RH1E6S15_0248.sL.t = ((56806752096 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0248.sL]
  rw [e0, e1] at h
  exact h

theorem band_0249 : RS5.BandZeros ((56806752096 : ℝ) / 65536) ((56811179603 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0249.s0 RH1E6S15_0249.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0249.s0 RH1E6S15_0249.rest = RH1E6S15_0249.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0249.s0 :: RH1E6S15_0249.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0249.s0.t = ((56806752096 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0249.s0]
  have e1 : RH1E6S15_0249.sL.t = ((56811179603 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0249.sL]
  rw [e0, e1] at h
  exact h

theorem part_031_0 : RS5.BandZeros ((56802359353 : ℝ) / 65536) ((56811179603 : ℝ) / 65536) 254 := by
  have g0 := band_0248
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0249
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56802359353 : ℝ) / 65536) ((56811179603 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_031_0 <;> assumption
