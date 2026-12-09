-- Prove2me | solution 1 for RH1E6S08.part_074_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:30:33.513101+00:00
-- url     : https://prove2.me/submissions/cb9793e0-9335-47d2-b6b6-e8d7676d0534

import Definitions.hex_85.hex_18.Def_RH1E6S08_D074_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0596 : RS5.BandZeros ((35520087037 : ℝ) / 65536) ((35524680302 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0596.s0 RH1E6S08_0596.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0596.s0 RH1E6S08_0596.rest = RH1E6S08_0596.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0596.s0 :: RH1E6S08_0596.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0596.s0.t = ((35520087037 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0596.s0]
  have e1 : RH1E6S08_0596.sL.t = ((35524680302 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0596.sL]
  rw [e0, e1] at h
  exact h

theorem band_0597 : RS5.BandZeros ((35524680302 : ℝ) / 65536) ((35529284125 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0597.s0 RH1E6S08_0597.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0597.s0 RH1E6S08_0597.rest = RH1E6S08_0597.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0597.s0 :: RH1E6S08_0597.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0597.s0.t = ((35524680302 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0597.s0]
  have e1 : RH1E6S08_0597.sL.t = ((35529284125 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0597.sL]
  rw [e0, e1] at h
  exact h

theorem part_074_2 : RS5.BandZeros ((35520087037 : ℝ) / 65536) ((35529284125 : ℝ) / 65536) 254 := by
  have g0 := band_0596
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0597
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35520087037 : ℝ) / 65536) ((35529284125 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_074_2 <;> assumption
