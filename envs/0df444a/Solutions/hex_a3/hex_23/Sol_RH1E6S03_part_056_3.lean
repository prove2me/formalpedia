-- Prove2me | solution 1 for RH1E6S03.part_056_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:21:53.854328+00:00
-- url     : https://prove2.me/submissions/67e4cf32-0ac5-414b-927b-ea619ee35eb6

import Definitions.hex_41.hex_a6.Def_RH1E6S03_D056_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0454 : RS5.BandZeros ((18611943829 : ℝ) / 65536) ((18616822601 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0454.s0 RH1E6S03_0454.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0454.s0 RH1E6S03_0454.rest = RH1E6S03_0454.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0454.s0 :: RH1E6S03_0454.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0454.s0.t = ((18611943829 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0454.s0]
  have e1 : RH1E6S03_0454.sL.t = ((18616822601 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0454.sL]
  rw [e0, e1] at h
  exact h

theorem band_0455 : RS5.BandZeros ((18616822601 : ℝ) / 65536) ((18621710858 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0455.s0 RH1E6S03_0455.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0455.s0 RH1E6S03_0455.rest = RH1E6S03_0455.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0455.s0 :: RH1E6S03_0455.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0455.s0.t = ((18616822601 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0455.s0]
  have e1 : RH1E6S03_0455.sL.t = ((18621710858 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0455.sL]
  rw [e0, e1] at h
  exact h

theorem part_056_3 : RS5.BandZeros ((18611943829 : ℝ) / 65536) ((18621710858 : ℝ) / 65536) 254 := by
  have g0 := band_0454
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0455
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18611943829 : ℝ) / 65536) ((18621710858 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_056_3 <;> assumption
