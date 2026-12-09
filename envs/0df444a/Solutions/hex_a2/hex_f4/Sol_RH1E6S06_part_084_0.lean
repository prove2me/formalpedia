-- Prove2me | solution 1 for RH1E6S06.part_084_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:40:24.451809+00:00
-- url     : https://prove2.me/submissions/6ffb30d8-fa3c-4a18-a9e6-044a464d71ad

import Definitions.hex_a4.hex_04.Def_RH1E6S06_D084_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0672 : RS5.BandZeros ((29374896224 : ℝ) / 65536) ((29379580307 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0672.s0 RH1E6S06_0672.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0672.s0 RH1E6S06_0672.rest = RH1E6S06_0672.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0672.s0 :: RH1E6S06_0672.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0672.s0.t = ((29374896224 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0672.s0]
  have e1 : RH1E6S06_0672.sL.t = ((29379580307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0672.sL]
  rw [e0, e1] at h
  exact h

theorem band_0673 : RS5.BandZeros ((29379580307 : ℝ) / 65536) ((29384246840 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0673.s0 RH1E6S06_0673.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0673.s0 RH1E6S06_0673.rest = RH1E6S06_0673.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0673.s0 :: RH1E6S06_0673.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0673.s0.t = ((29379580307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0673.s0]
  have e1 : RH1E6S06_0673.sL.t = ((29384246840 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0673.sL]
  rw [e0, e1] at h
  exact h

theorem part_084_0 : RS5.BandZeros ((29374896224 : ℝ) / 65536) ((29384246840 : ℝ) / 65536) 254 := by
  have g0 := band_0672
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0673
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29374896224 : ℝ) / 65536) ((29384246840 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_084_0 <;> assumption
