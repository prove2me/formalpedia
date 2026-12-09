-- Prove2me | solution 1 for RH1E6S10.part_027_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:31:51.413076+00:00
-- url     : https://prove2.me/submissions/9264fc5f-a7b9-4d60-b1bb-947762dc3464

import Definitions.hex_6e.hex_d4.Def_RH1E6S10_D027_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0216 : RS5.BandZeros ((40305661792 : ℝ) / 65536) ((40310194633 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0216.s0 RH1E6S10_0216.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0216.s0 RH1E6S10_0216.rest = RH1E6S10_0216.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0216.s0 :: RH1E6S10_0216.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0216.s0.t = ((40305661792 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0216.s0]
  have e1 : RH1E6S10_0216.sL.t = ((40310194633 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0216.sL]
  rw [e0, e1] at h
  exact h

theorem band_0217 : RS5.BandZeros ((40310194633 : ℝ) / 65536) ((40314745346 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0217.s0 RH1E6S10_0217.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0217.s0 RH1E6S10_0217.rest = RH1E6S10_0217.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0217.s0 :: RH1E6S10_0217.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0217.s0.t = ((40310194633 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0217.s0]
  have e1 : RH1E6S10_0217.sL.t = ((40314745346 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0217.sL]
  rw [e0, e1] at h
  exact h

theorem part_027_0 : RS5.BandZeros ((40305661792 : ℝ) / 65536) ((40314745346 : ℝ) / 65536) 254 := by
  have g0 := band_0216
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0217
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40305661792 : ℝ) / 65536) ((40314745346 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_027_0 <;> assumption
