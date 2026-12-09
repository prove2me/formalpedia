-- Prove2me | solution 1 for RH1E6S11.part_083_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:58:51.677112+00:00
-- url     : https://prove2.me/submissions/9459c651-5f09-4640-beaf-cedbd1de45d6

import Definitions.hex_30.hex_59.Def_RH1E6S11_D083_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0666 : RS5.BandZeros ((45605701484 : ℝ) / 65536) ((45610212704 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0666.s0 RH1E6S11_0666.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0666.s0 RH1E6S11_0666.rest = RH1E6S11_0666.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0666.s0 :: RH1E6S11_0666.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0666.s0.t = ((45605701484 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0666.s0]
  have e1 : RH1E6S11_0666.sL.t = ((45610212704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0666.sL]
  rw [e0, e1] at h
  exact h

theorem band_0667 : RS5.BandZeros ((45610212704 : ℝ) / 65536) ((45614697298 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0667.s0 RH1E6S11_0667.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0667.s0 RH1E6S11_0667.rest = RH1E6S11_0667.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0667.s0 :: RH1E6S11_0667.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0667.s0.t = ((45610212704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0667.s0]
  have e1 : RH1E6S11_0667.sL.t = ((45614697298 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0667.sL]
  rw [e0, e1] at h
  exact h

theorem part_083_1 : RS5.BandZeros ((45605701484 : ℝ) / 65536) ((45614697298 : ℝ) / 65536) 254 := by
  have g0 := band_0666
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0667
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45605701484 : ℝ) / 65536) ((45614697298 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_083_1 <;> assumption
