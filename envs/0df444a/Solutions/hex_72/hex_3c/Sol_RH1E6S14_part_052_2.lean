-- Prove2me | solution 1 for RH1E6S14.part_052_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:32:11.53681+00:00
-- url     : https://prove2.me/submissions/73d5dc94-7762-4f6a-ba94-044e03a58224

import Definitions.hex_3c.hex_f3.Def_RH1E6S14_D052_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0420 : RS5.BandZeros ((54294569440 : ℝ) / 65536) ((54299010657 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0420.s0 RH1E6S14_0420.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0420.s0 RH1E6S14_0420.rest = RH1E6S14_0420.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0420.s0 :: RH1E6S14_0420.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0420.s0.t = ((54294569440 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0420.s0]
  have e1 : RH1E6S14_0420.sL.t = ((54299010657 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0420.sL]
  rw [e0, e1] at h
  exact h

theorem band_0421 : RS5.BandZeros ((54299010657 : ℝ) / 65536) ((54303452383 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0421.s0 RH1E6S14_0421.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0421.s0 RH1E6S14_0421.rest = RH1E6S14_0421.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0421.s0 :: RH1E6S14_0421.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0421.s0.t = ((54299010657 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0421.s0]
  have e1 : RH1E6S14_0421.sL.t = ((54303452383 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0421.sL]
  rw [e0, e1] at h
  exact h

theorem part_052_2 : RS5.BandZeros ((54294569440 : ℝ) / 65536) ((54303452383 : ℝ) / 65536) 254 := by
  have g0 := band_0420
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0421
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54294569440 : ℝ) / 65536) ((54303452383 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_052_2 <;> assumption
