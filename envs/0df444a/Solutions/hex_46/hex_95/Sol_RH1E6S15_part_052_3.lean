-- Prove2me | solution 1 for RH1E6S15.part_052_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:01:04.631324+00:00
-- url     : https://prove2.me/submissions/3691090a-662a-4b31-b8b2-5b69805ffbff

import Definitions.hex_1f.hex_1a.Def_RH1E6S15_D052_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0422 : RS5.BandZeros ((57570780014 : ℝ) / 65536) ((57575209068 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0422.s0 RH1E6S15_0422.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0422.s0 RH1E6S15_0422.rest = RH1E6S15_0422.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0422.s0 :: RH1E6S15_0422.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0422.s0.t = ((57570780014 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0422.s0]
  have e1 : RH1E6S15_0422.sL.t = ((57575209068 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0422.sL]
  rw [e0, e1] at h
  exact h

theorem band_0423 : RS5.BandZeros ((57575209068 : ℝ) / 65536) ((57579608245 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0423.s0 RH1E6S15_0423.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0423.s0 RH1E6S15_0423.rest = RH1E6S15_0423.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0423.s0 :: RH1E6S15_0423.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0423.s0.t = ((57575209068 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0423.s0]
  have e1 : RH1E6S15_0423.sL.t = ((57579608245 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0423.sL]
  rw [e0, e1] at h
  exact h

theorem part_052_3 : RS5.BandZeros ((57570780014 : ℝ) / 65536) ((57579608245 : ℝ) / 65536) 254 := by
  have g0 := band_0422
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0423
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57570780014 : ℝ) / 65536) ((57579608245 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_052_3 <;> assumption
