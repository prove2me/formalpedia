-- Prove2me | solution 1 for RH1E6S06.part_034_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:38:19.041173+00:00
-- url     : https://prove2.me/submissions/d689f5db-3516-4053-80bc-1586a325cbad

import Definitions.hex_eb.hex_59.Def_RH1E6S06_D034_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0272 : RS5.BandZeros ((27497578957 : ℝ) / 65536) ((27502261295 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0272.s0 RH1E6S06_0272.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0272.s0 RH1E6S06_0272.rest = RH1E6S06_0272.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0272.s0 :: RH1E6S06_0272.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0272.s0.t = ((27497578957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0272.s0]
  have e1 : RH1E6S06_0272.sL.t = ((27502261295 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0272.sL]
  rw [e0, e1] at h
  exact h

theorem band_0273 : RS5.BandZeros ((27502261295 : ℝ) / 65536) ((27506969991 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0273.s0 RH1E6S06_0273.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0273.s0 RH1E6S06_0273.rest = RH1E6S06_0273.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0273.s0 :: RH1E6S06_0273.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0273.s0.t = ((27502261295 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0273.s0]
  have e1 : RH1E6S06_0273.sL.t = ((27506969991 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0273.sL]
  rw [e0, e1] at h
  exact h

theorem part_034_0 : RS5.BandZeros ((27497578957 : ℝ) / 65536) ((27506969991 : ℝ) / 65536) 254 := by
  have g0 := band_0272
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0273
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27497578957 : ℝ) / 65536) ((27506969991 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_034_0 <;> assumption
