-- Prove2me | solution 1 for RH1E6S16.part_012_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:41:26.131797+00:00
-- url     : https://prove2.me/submissions/58811180-3d89-4b01-9e7f-ab62a056b4f1

import Definitions.hex_7f.hex_ca.Def_RH1E6S16_D012_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0100 : RS5.BandZeros ((59422744939 : ℝ) / 65536) ((59427144970 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0100.s0 RH1E6S16_0100.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0100.s0 RH1E6S16_0100.rest = RH1E6S16_0100.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0100.s0 :: RH1E6S16_0100.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0100.s0.t = ((59422744939 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0100.s0]
  have e1 : RH1E6S16_0100.sL.t = ((59427144970 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0100.sL]
  rw [e0, e1] at h
  exact h

theorem band_0101 : RS5.BandZeros ((59427144970 : ℝ) / 65536) ((59431539712 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0101.s0 RH1E6S16_0101.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0101.s0 RH1E6S16_0101.rest = RH1E6S16_0101.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0101.s0 :: RH1E6S16_0101.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0101.s0.t = ((59427144970 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0101.s0]
  have e1 : RH1E6S16_0101.sL.t = ((59431539712 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0101.sL]
  rw [e0, e1] at h
  exact h

theorem part_012_2 : RS5.BandZeros ((59422744939 : ℝ) / 65536) ((59431539712 : ℝ) / 65536) 254 := by
  have g0 := band_0100
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0101
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59422744939 : ℝ) / 65536) ((59431539712 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_012_2 <;> assumption
