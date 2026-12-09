-- Prove2me | solution 1 for RH1E6S01.part_039_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:43:25.964186+00:00
-- url     : https://prove2.me/submissions/07410f5f-a91a-41e1-91b9-cd149e2c39d2

import Definitions.hex_57.hex_c3.Def_RH1E6S01_D039_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0316 : RS5.BandZeros ((11457059148 : ℝ) / 65536) ((11462169184 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0316.s0 RH1E6S01_0316.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0316.s0 RH1E6S01_0316.rest = RH1E6S01_0316.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0316.s0 :: RH1E6S01_0316.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0316.s0.t = ((11457059148 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0316.s0]
  have e1 : RH1E6S01_0316.sL.t = ((11462169184 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0316.sL]
  rw [e0, e1] at h
  exact h

theorem band_0317 : RS5.BandZeros ((11462169184 : ℝ) / 65536) ((11467278997 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0317.s0 RH1E6S01_0317.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0317.s0 RH1E6S01_0317.rest = RH1E6S01_0317.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0317.s0 :: RH1E6S01_0317.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0317.s0.t = ((11462169184 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0317.s0]
  have e1 : RH1E6S01_0317.sL.t = ((11467278997 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0317.sL]
  rw [e0, e1] at h
  exact h

theorem part_039_2 : RS5.BandZeros ((11457059148 : ℝ) / 65536) ((11467278997 : ℝ) / 65536) 254 := by
  have g0 := band_0316
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0317
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11457059148 : ℝ) / 65536) ((11467278997 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_039_2 <;> assumption
