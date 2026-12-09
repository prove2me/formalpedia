-- Prove2me | solution 1 for RH1E6S10.part_021_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:18:05.702049+00:00
-- url     : https://prove2.me/submissions/4b1aa412-8d13-4bb3-a0af-a4d2a75684bb

import Definitions.hex_d2.hex_c2.Def_RH1E6S10_D021_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0168 : RS5.BandZeros ((40087172735 : ℝ) / 65536) ((40091707721 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0168.s0 RH1E6S10_0168.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0168.s0 RH1E6S10_0168.rest = RH1E6S10_0168.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0168.s0 :: RH1E6S10_0168.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0168.s0.t = ((40087172735 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0168.s0]
  have e1 : RH1E6S10_0168.sL.t = ((40091707721 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0168.sL]
  rw [e0, e1] at h
  exact h

theorem band_0169 : RS5.BandZeros ((40091707721 : ℝ) / 65536) ((40096251625 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0169.s0 RH1E6S10_0169.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0169.s0 RH1E6S10_0169.rest = RH1E6S10_0169.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0169.s0 :: RH1E6S10_0169.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0169.s0.t = ((40091707721 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0169.s0]
  have e1 : RH1E6S10_0169.sL.t = ((40096251625 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0169.sL]
  rw [e0, e1] at h
  exact h

theorem part_021_0 : RS5.BandZeros ((40087172735 : ℝ) / 65536) ((40096251625 : ℝ) / 65536) 254 := by
  have g0 := band_0168
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0169
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40087172735 : ℝ) / 65536) ((40096251625 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_021_0 <;> assumption
