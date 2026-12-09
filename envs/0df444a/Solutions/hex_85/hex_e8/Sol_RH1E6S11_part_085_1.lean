-- Prove2me | solution 1 for RH1E6S11.part_085_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:07:21.756845+00:00
-- url     : https://prove2.me/submissions/44372387-03db-4d4f-8c86-c21da72c0aa5

import Definitions.hex_88.hex_78.Def_RH1E6S11_D085_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0682 : RS5.BandZeros ((45677752337 : ℝ) / 65536) ((45682236360 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0682.s0 RH1E6S11_0682.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0682.s0 RH1E6S11_0682.rest = RH1E6S11_0682.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0682.s0 :: RH1E6S11_0682.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0682.s0.t = ((45677752337 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0682.s0]
  have e1 : RH1E6S11_0682.sL.t = ((45682236360 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0682.sL]
  rw [e0, e1] at h
  exact h

theorem band_0683 : RS5.BandZeros ((45682236360 : ℝ) / 65536) ((45686755790 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0683.s0 RH1E6S11_0683.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0683.s0 RH1E6S11_0683.rest = RH1E6S11_0683.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0683.s0 :: RH1E6S11_0683.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0683.s0.t = ((45682236360 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0683.s0]
  have e1 : RH1E6S11_0683.sL.t = ((45686755790 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0683.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_1 : RS5.BandZeros ((45677752337 : ℝ) / 65536) ((45686755790 : ℝ) / 65536) 254 := by
  have g0 := band_0682
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0683
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45677752337 : ℝ) / 65536) ((45686755790 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_085_1 <;> assumption
