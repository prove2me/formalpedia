-- Prove2me | solution 1 for RH1E6S04.part_019_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:05:44.310473+00:00
-- url     : https://prove2.me/submissions/7478e4e3-fd28-4c69-87e4-8293cc91c80c

import Definitions.hex_fc.hex_16.Def_RH1E6S04_D019_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0154 : RS5.BandZeros ((20407016839 : ℝ) / 65536) ((20411854065 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0154.s0 RH1E6S04_0154.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0154.s0 RH1E6S04_0154.rest = RH1E6S04_0154.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0154.s0 :: RH1E6S04_0154.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0154.s0.t = ((20407016839 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0154.s0]
  have e1 : RH1E6S04_0154.sL.t = ((20411854065 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0154.sL]
  rw [e0, e1] at h
  exact h

theorem band_0155 : RS5.BandZeros ((20411854065 : ℝ) / 65536) ((20416681663 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0155.s0 RH1E6S04_0155.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0155.s0 RH1E6S04_0155.rest = RH1E6S04_0155.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0155.s0 :: RH1E6S04_0155.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0155.s0.t = ((20411854065 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0155.s0]
  have e1 : RH1E6S04_0155.sL.t = ((20416681663 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0155.sL]
  rw [e0, e1] at h
  exact h

theorem part_019_1 : RS5.BandZeros ((20407016839 : ℝ) / 65536) ((20416681663 : ℝ) / 65536) 254 := by
  have g0 := band_0154
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0155
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20407016839 : ℝ) / 65536) ((20416681663 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_019_1 <;> assumption
