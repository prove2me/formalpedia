-- Prove2me | solution 1 for RH1E6S10.part_042_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:49:32.543375+00:00
-- url     : https://prove2.me/submissions/87b499b6-e8c5-4e60-b445-f4e3eddef6b8

import Definitions.hex_2d.hex_ec.Def_RH1E6S10_D042_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0342 : RS5.BandZeros ((40878680384 : ℝ) / 65536) ((40883234505 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0342.s0 RH1E6S10_0342.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0342.s0 RH1E6S10_0342.rest = RH1E6S10_0342.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0342.s0 :: RH1E6S10_0342.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0342.s0.t = ((40878680384 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0342.s0]
  have e1 : RH1E6S10_0342.sL.t = ((40883234505 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0342.sL]
  rw [e0, e1] at h
  exact h

theorem band_0343 : RS5.BandZeros ((40883234505 : ℝ) / 65536) ((40887788583 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0343.s0 RH1E6S10_0343.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0343.s0 RH1E6S10_0343.rest = RH1E6S10_0343.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0343.s0 :: RH1E6S10_0343.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0343.s0.t = ((40883234505 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0343.s0]
  have e1 : RH1E6S10_0343.sL.t = ((40887788583 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0343.sL]
  rw [e0, e1] at h
  exact h

theorem part_042_3 : RS5.BandZeros ((40878680384 : ℝ) / 65536) ((40887788583 : ℝ) / 65536) 254 := by
  have g0 := band_0342
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0343
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40878680384 : ℝ) / 65536) ((40887788583 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_042_3 <;> assumption
