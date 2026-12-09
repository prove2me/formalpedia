-- Prove2me | solution 1 for RH1E6S08.part_074_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:30:35.439193+00:00
-- url     : https://prove2.me/submissions/24f719c6-c803-4761-91ce-8e1ef0bc0731

import Definitions.hex_22.hex_f6.Def_RH1E6S08_D074_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0598 : RS5.BandZeros ((35529284125 : ℝ) / 65536) ((35533888294 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0598.s0 RH1E6S08_0598.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0598.s0 RH1E6S08_0598.rest = RH1E6S08_0598.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0598.s0 :: RH1E6S08_0598.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0598.s0.t = ((35529284125 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0598.s0]
  have e1 : RH1E6S08_0598.sL.t = ((35533888294 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0598.sL]
  rw [e0, e1] at h
  exact h

theorem band_0599 : RS5.BandZeros ((35533888294 : ℝ) / 65536) ((35538484882 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0599.s0 RH1E6S08_0599.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0599.s0 RH1E6S08_0599.rest = RH1E6S08_0599.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0599.s0 :: RH1E6S08_0599.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0599.s0.t = ((35533888294 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0599.s0]
  have e1 : RH1E6S08_0599.sL.t = ((35538484882 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0599.sL]
  rw [e0, e1] at h
  exact h

theorem part_074_3 : RS5.BandZeros ((35529284125 : ℝ) / 65536) ((35538484882 : ℝ) / 65536) 254 := by
  have g0 := band_0598
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0599
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35529284125 : ℝ) / 65536) ((35538484882 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_074_3 <;> assumption
