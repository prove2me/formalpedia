-- Prove2me | solution 1 for RH1E6S15.part_020_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:03:29.395522+00:00
-- url     : https://prove2.me/submissions/2dd97990-7443-41bc-acac-85f91b9723d7

import Definitions.hex_6a.hex_2b.Def_RH1E6S15_D020_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0160 : RS5.BandZeros ((56413364620 : ℝ) / 65536) ((56417797005 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0160.s0 RH1E6S15_0160.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0160.s0 RH1E6S15_0160.rest = RH1E6S15_0160.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0160.s0 :: RH1E6S15_0160.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0160.s0.t = ((56413364620 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0160.s0]
  have e1 : RH1E6S15_0160.sL.t = ((56417797005 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0160.sL]
  rw [e0, e1] at h
  exact h

theorem band_0161 : RS5.BandZeros ((56417797005 : ℝ) / 65536) ((56422220262 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0161.s0 RH1E6S15_0161.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0161.s0 RH1E6S15_0161.rest = RH1E6S15_0161.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0161.s0 :: RH1E6S15_0161.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0161.s0.t = ((56417797005 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0161.s0]
  have e1 : RH1E6S15_0161.sL.t = ((56422220262 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0161.sL]
  rw [e0, e1] at h
  exact h

theorem part_020_0 : RS5.BandZeros ((56413364620 : ℝ) / 65536) ((56422220262 : ℝ) / 65536) 254 := by
  have g0 := band_0160
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0161
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56413364620 : ℝ) / 65536) ((56422220262 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_020_0 <;> assumption
