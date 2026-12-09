-- Prove2me | solution 1 for RH1E6S04.part_070_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:03:11.814601+00:00
-- url     : https://prove2.me/submissions/8933e495-2b71-477c-80d7-535ce0d89b7c

import Definitions.hex_0c.hex_64.Def_RH1E6S04_D070_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0566 : RS5.BandZeros ((22391328084 : ℝ) / 65536) ((22396124149 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0566.s0 RH1E6S04_0566.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0566.s0 RH1E6S04_0566.rest = RH1E6S04_0566.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0566.s0 :: RH1E6S04_0566.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0566.s0.t = ((22391328084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0566.s0]
  have e1 : RH1E6S04_0566.sL.t = ((22396124149 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0566.sL]
  rw [e0, e1] at h
  exact h

theorem band_0567 : RS5.BandZeros ((22396124149 : ℝ) / 65536) ((22400920120 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0567.s0 RH1E6S04_0567.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0567.s0 RH1E6S04_0567.rest = RH1E6S04_0567.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0567.s0 :: RH1E6S04_0567.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0567.s0.t = ((22396124149 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0567.s0]
  have e1 : RH1E6S04_0567.sL.t = ((22400920120 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0567.sL]
  rw [e0, e1] at h
  exact h

theorem part_070_3 : RS5.BandZeros ((22391328084 : ℝ) / 65536) ((22400920120 : ℝ) / 65536) 254 := by
  have g0 := band_0566
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0567
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22391328084 : ℝ) / 65536) ((22400920120 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_070_3 <;> assumption
