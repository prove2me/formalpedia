-- Prove2me | solution 1 for RH1E6S03.part_031_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:23:03.25345+00:00
-- url     : https://prove2.me/submissions/442878ae-c0fa-496a-9380-2e758828ebb3

import Definitions.hex_9a.hex_69.Def_RH1E6S03_D031_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0250 : RS5.BandZeros ((17614130602 : ℝ) / 65536) ((17619034580 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0250.s0 RH1E6S03_0250.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0250.s0 RH1E6S03_0250.rest = RH1E6S03_0250.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0250.s0 :: RH1E6S03_0250.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0250.s0.t = ((17614130602 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0250.s0]
  have e1 : RH1E6S03_0250.sL.t = ((17619034580 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0250.sL]
  rw [e0, e1] at h
  exact h

theorem band_0251 : RS5.BandZeros ((17619034580 : ℝ) / 65536) ((17623928776 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0251.s0 RH1E6S03_0251.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0251.s0 RH1E6S03_0251.rest = RH1E6S03_0251.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0251.s0 :: RH1E6S03_0251.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0251.s0.t = ((17619034580 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0251.s0]
  have e1 : RH1E6S03_0251.sL.t = ((17623928776 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0251.sL]
  rw [e0, e1] at h
  exact h

theorem part_031_1 : RS5.BandZeros ((17614130602 : ℝ) / 65536) ((17623928776 : ℝ) / 65536) 254 := by
  have g0 := band_0250
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0251
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17614130602 : ℝ) / 65536) ((17623928776 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_031_1 <;> assumption
