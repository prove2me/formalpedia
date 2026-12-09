-- Prove2me | solution 1 for RH1E6S16.part_044_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:40:02.853628+00:00
-- url     : https://prove2.me/submissions/18359c94-4908-4700-8519-86397ca98794

import Definitions.hex_02.hex_d8.Def_RH1E6S16_D044_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0354 : RS5.BandZeros ((60539975451 : ℝ) / 65536) ((60544387085 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0354.s0 RH1E6S16_0354.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0354.s0 RH1E6S16_0354.rest = RH1E6S16_0354.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0354.s0 :: RH1E6S16_0354.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0354.s0.t = ((60539975451 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0354.s0]
  have e1 : RH1E6S16_0354.sL.t = ((60544387085 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0354.sL]
  rw [e0, e1] at h
  exact h

theorem band_0355 : RS5.BandZeros ((60544387085 : ℝ) / 65536) ((60548770298 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0355.s0 RH1E6S16_0355.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0355.s0 RH1E6S16_0355.rest = RH1E6S16_0355.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0355.s0 :: RH1E6S16_0355.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0355.s0.t = ((60544387085 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0355.s0]
  have e1 : RH1E6S16_0355.sL.t = ((60548770298 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0355.sL]
  rw [e0, e1] at h
  exact h

theorem part_044_1 : RS5.BandZeros ((60539975451 : ℝ) / 65536) ((60548770298 : ℝ) / 65536) 254 := by
  have g0 := band_0354
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0355
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60539975451 : ℝ) / 65536) ((60548770298 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_044_1 <;> assumption
