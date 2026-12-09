-- Prove2me | solution 1 for RH1E6S11.part_038_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:50:47.959023+00:00
-- url     : https://prove2.me/submissions/b256aa87-e561-46ec-9cfe-a8b57870f7e2

import Definitions.hex_a3.hex_87.Def_RH1E6S11_D038_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0310 : RS5.BandZeros ((44000407251 : ℝ) / 65536) ((44004919096 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0310.s0 RH1E6S11_0310.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0310.s0 RH1E6S11_0310.rest = RH1E6S11_0310.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0310.s0 :: RH1E6S11_0310.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0310.s0.t = ((44000407251 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0310.s0]
  have e1 : RH1E6S11_0310.sL.t = ((44004919096 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0310.sL]
  rw [e0, e1] at h
  exact h

theorem band_0311 : RS5.BandZeros ((44004919096 : ℝ) / 65536) ((44009417565 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0311.s0 RH1E6S11_0311.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0311.s0 RH1E6S11_0311.rest = RH1E6S11_0311.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0311.s0 :: RH1E6S11_0311.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0311.s0.t = ((44004919096 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0311.s0]
  have e1 : RH1E6S11_0311.sL.t = ((44009417565 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0311.sL]
  rw [e0, e1] at h
  exact h

theorem part_038_3 : RS5.BandZeros ((44000407251 : ℝ) / 65536) ((44009417565 : ℝ) / 65536) 254 := by
  have g0 := band_0310
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0311
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44000407251 : ℝ) / 65536) ((44009417565 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_038_3 <;> assumption
