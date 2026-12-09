-- Prove2me | solution 1 for RH1E6S17.part_041_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:57:37.368906+00:00
-- url     : https://prove2.me/submissions/7fe5fb13-8fb7-4ac3-bcfb-41336c775661

import Definitions.hex_d4.hex_25.Def_RH1E6S17_D041_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0334 : RS5.BandZeros ((63722310606 : ℝ) / 65536) ((63726712780 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0334.s0 RH1E6S17_0334.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0334.s0 RH1E6S17_0334.rest = RH1E6S17_0334.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0334.s0 :: RH1E6S17_0334.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0334.s0.t = ((63722310606 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0334.s0]
  have e1 : RH1E6S17_0334.sL.t = ((63726712780 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0334.sL]
  rw [e0, e1] at h
  exact h

theorem band_0335 : RS5.BandZeros ((63726712780 : ℝ) / 65536) ((63731071855 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0335.s0 RH1E6S17_0335.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0335.s0 RH1E6S17_0335.rest = RH1E6S17_0335.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0335.s0 :: RH1E6S17_0335.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0335.s0.t = ((63726712780 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0335.s0]
  have e1 : RH1E6S17_0335.sL.t = ((63731071855 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0335.sL]
  rw [e0, e1] at h
  exact h

theorem part_041_3 : RS5.BandZeros ((63722310606 : ℝ) / 65536) ((63731071855 : ℝ) / 65536) 254 := by
  have g0 := band_0334
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0335
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63722310606 : ℝ) / 65536) ((63731071855 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_041_3 <;> assumption
