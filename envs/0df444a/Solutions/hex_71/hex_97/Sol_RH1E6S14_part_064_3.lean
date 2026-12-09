-- Prove2me | solution 1 for RH1E6S14.part_064_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:10:58.96073+00:00
-- url     : https://prove2.me/submissions/076eb95c-f5e9-4c89-80b4-42c3f9b46bb5

import Definitions.hex_8d.hex_07.Def_RH1E6S14_D064_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0518 : RS5.BandZeros ((54729136548 : ℝ) / 65536) ((54733551594 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0518.s0 RH1E6S14_0518.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0518.s0 RH1E6S14_0518.rest = RH1E6S14_0518.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0518.s0 :: RH1E6S14_0518.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0518.s0.t = ((54729136548 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0518.s0]
  have e1 : RH1E6S14_0518.sL.t = ((54733551594 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0518.sL]
  rw [e0, e1] at h
  exact h

theorem band_0519 : RS5.BandZeros ((54733551594 : ℝ) / 65536) ((54737999391 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0519.s0 RH1E6S14_0519.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0519.s0 RH1E6S14_0519.rest = RH1E6S14_0519.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0519.s0 :: RH1E6S14_0519.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0519.s0.t = ((54733551594 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0519.s0]
  have e1 : RH1E6S14_0519.sL.t = ((54737999391 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0519.sL]
  rw [e0, e1] at h
  exact h

theorem part_064_3 : RS5.BandZeros ((54729136548 : ℝ) / 65536) ((54737999391 : ℝ) / 65536) 254 := by
  have g0 := band_0518
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0519
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54729136548 : ℝ) / 65536) ((54737999391 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_064_3 <;> assumption
