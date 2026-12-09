-- Prove2me | solution 1 for RH1E6S03.part_048_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:02:24.77198+00:00
-- url     : https://prove2.me/submissions/61f4787f-7f7a-412a-8b71-9e6983b54551

import Definitions.hex_f2.hex_a7.Def_RH1E6S03_D048_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0388 : RS5.BandZeros ((18289688752 : ℝ) / 65536) ((18294575486 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0388.s0 RH1E6S03_0388.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0388.s0 RH1E6S03_0388.rest = RH1E6S03_0388.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0388.s0 :: RH1E6S03_0388.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0388.s0.t = ((18289688752 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0388.s0]
  have e1 : RH1E6S03_0388.sL.t = ((18294575486 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0388.sL]
  rw [e0, e1] at h
  exact h

theorem band_0389 : RS5.BandZeros ((18294575486 : ℝ) / 65536) ((18299452478 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0389.s0 RH1E6S03_0389.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0389.s0 RH1E6S03_0389.rest = RH1E6S03_0389.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0389.s0 :: RH1E6S03_0389.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0389.s0.t = ((18294575486 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0389.s0]
  have e1 : RH1E6S03_0389.sL.t = ((18299452478 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0389.sL]
  rw [e0, e1] at h
  exact h

theorem part_048_2 : RS5.BandZeros ((18289688752 : ℝ) / 65536) ((18299452478 : ℝ) / 65536) 254 := by
  have g0 := band_0388
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0389
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18289688752 : ℝ) / 65536) ((18299452478 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_048_2 <;> assumption
