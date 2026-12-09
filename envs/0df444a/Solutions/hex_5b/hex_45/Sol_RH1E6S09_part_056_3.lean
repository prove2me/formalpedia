-- Prove2me | solution 1 for RH1E6S09.part_056_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:47:51.545845+00:00
-- url     : https://prove2.me/submissions/8f84b0be-38b4-49ff-96d7-9dcca2a6319e

import Definitions.hex_a5.hex_50.Def_RH1E6S09_D056_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0454 : RS5.BandZeros ((38125933256 : ℝ) / 65536) ((38130499318 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0454.s0 RH1E6S09_0454.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0454.s0 RH1E6S09_0454.rest = RH1E6S09_0454.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0454.s0 :: RH1E6S09_0454.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0454.s0.t = ((38125933256 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0454.s0]
  have e1 : RH1E6S09_0454.sL.t = ((38130499318 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0454.sL]
  rw [e0, e1] at h
  exact h

theorem band_0455 : RS5.BandZeros ((38130499318 : ℝ) / 65536) ((38135083577 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0455.s0 RH1E6S09_0455.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0455.s0 RH1E6S09_0455.rest = RH1E6S09_0455.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0455.s0 :: RH1E6S09_0455.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0455.s0.t = ((38130499318 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0455.s0]
  have e1 : RH1E6S09_0455.sL.t = ((38135083577 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0455.sL]
  rw [e0, e1] at h
  exact h

theorem part_056_3 : RS5.BandZeros ((38125933256 : ℝ) / 65536) ((38135083577 : ℝ) / 65536) 254 := by
  have g0 := band_0454
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0455
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38125933256 : ℝ) / 65536) ((38135083577 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_056_3 <;> assumption
