-- Prove2me | solution 1 for RH1E6S12.part_075_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T16:55:59.189828+00:00
-- url     : https://prove2.me/submissions/54ba0433-4699-4813-9e4e-5d55b7daf138

import Definitions.hex_80.hex_67.Def_RH1E6S12_D075_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0600 : RS5.BandZeros ((48568599150 : ℝ) / 65536) ((48573060889 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0600.s0 RH1E6S12_0600.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0600.s0 RH1E6S12_0600.rest = RH1E6S12_0600.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0600.s0 :: RH1E6S12_0600.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0600.s0.t = ((48568599150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0600.s0]
  have e1 : RH1E6S12_0600.sL.t = ((48573060889 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0600.sL]
  rw [e0, e1] at h
  exact h

theorem band_0601 : RS5.BandZeros ((48573060889 : ℝ) / 65536) ((48577561197 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0601.s0 RH1E6S12_0601.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0601.s0 RH1E6S12_0601.rest = RH1E6S12_0601.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0601.s0 :: RH1E6S12_0601.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0601.s0.t = ((48573060889 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0601.s0]
  have e1 : RH1E6S12_0601.sL.t = ((48577561197 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0601.sL]
  rw [e0, e1] at h
  exact h

theorem part_075_0 : RS5.BandZeros ((48568599150 : ℝ) / 65536) ((48577561197 : ℝ) / 65536) 254 := by
  have g0 := band_0600
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0601
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48568599150 : ℝ) / 65536) ((48577561197 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_075_0 <;> assumption
