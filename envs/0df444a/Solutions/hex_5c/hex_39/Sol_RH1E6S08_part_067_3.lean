-- Prove2me | solution 1 for RH1E6S08.part_067_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:11:05.413663+00:00
-- url     : https://prove2.me/submissions/460f37ce-7c46-4cc0-8926-2bc6d17366a3

import Definitions.hex_a4.hex_51.Def_RH1E6S08_D067_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0542 : RS5.BandZeros ((35271548503 : ℝ) / 65536) ((35276144964 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0542.s0 RH1E6S08_0542.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0542.s0 RH1E6S08_0542.rest = RH1E6S08_0542.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0542.s0 :: RH1E6S08_0542.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0542.s0.t = ((35271548503 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0542.s0]
  have e1 : RH1E6S08_0542.sL.t = ((35276144964 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0542.sL]
  rw [e0, e1] at h
  exact h

theorem band_0543 : RS5.BandZeros ((35276144964 : ℝ) / 65536) ((35280734601 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0543.s0 RH1E6S08_0543.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0543.s0 RH1E6S08_0543.rest = RH1E6S08_0543.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0543.s0 :: RH1E6S08_0543.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0543.s0.t = ((35276144964 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0543.s0]
  have e1 : RH1E6S08_0543.sL.t = ((35280734601 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0543.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_3 : RS5.BandZeros ((35271548503 : ℝ) / 65536) ((35280734601 : ℝ) / 65536) 254 := by
  have g0 := band_0542
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0543
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35271548503 : ℝ) / 65536) ((35280734601 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_067_3 <;> assumption
