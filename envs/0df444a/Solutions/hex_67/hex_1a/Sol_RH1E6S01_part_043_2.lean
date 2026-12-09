-- Prove2me | solution 1 for RH1E6S01.part_043_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:50:33.209203+00:00
-- url     : https://prove2.me/submissions/e7ced12a-2e3f-4b7f-9938-86d0c60b6ae8

import Definitions.hex_69.hex_6b.Def_RH1E6S01_D043_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0348 : RS5.BandZeros ((11620470512 : ℝ) / 65536) ((11625563442 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0348.s0 RH1E6S01_0348.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0348.s0 RH1E6S01_0348.rest = RH1E6S01_0348.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0348.s0 :: RH1E6S01_0348.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0348.s0.t = ((11620470512 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0348.s0]
  have e1 : RH1E6S01_0348.sL.t = ((11625563442 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0348.sL]
  rw [e0, e1] at h
  exact h

theorem band_0349 : RS5.BandZeros ((11625563442 : ℝ) / 65536) ((11630676244 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0349.s0 RH1E6S01_0349.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0349.s0 RH1E6S01_0349.rest = RH1E6S01_0349.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0349.s0 :: RH1E6S01_0349.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0349.s0.t = ((11625563442 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0349.s0]
  have e1 : RH1E6S01_0349.sL.t = ((11630676244 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0349.sL]
  rw [e0, e1] at h
  exact h

theorem part_043_2 : RS5.BandZeros ((11620470512 : ℝ) / 65536) ((11630676244 : ℝ) / 65536) 254 := by
  have g0 := band_0348
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0349
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11620470512 : ℝ) / 65536) ((11630676244 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_043_2 <;> assumption
