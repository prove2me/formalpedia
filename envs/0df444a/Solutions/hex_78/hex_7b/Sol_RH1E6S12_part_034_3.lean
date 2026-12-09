-- Prove2me | solution 1 for RH1E6S12.part_034_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:06:25.201792+00:00
-- url     : https://prove2.me/submissions/834d1c78-33a3-4ebf-a208-2d08edee8a5b

import Definitions.hex_ef.hex_e7.Def_RH1E6S12_D034_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0278 : RS5.BandZeros ((47124774316 : ℝ) / 65536) ((47129272847 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0278.s0 RH1E6S12_0278.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0278.s0 RH1E6S12_0278.rest = RH1E6S12_0278.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0278.s0 :: RH1E6S12_0278.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0278.s0.t = ((47124774316 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0278.s0]
  have e1 : RH1E6S12_0278.sL.t = ((47129272847 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0278.sL]
  rw [e0, e1] at h
  exact h

theorem band_0279 : RS5.BandZeros ((47129272847 : ℝ) / 65536) ((47133777111 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0279.s0 RH1E6S12_0279.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0279.s0 RH1E6S12_0279.rest = RH1E6S12_0279.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0279.s0 :: RH1E6S12_0279.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0279.s0.t = ((47129272847 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0279.s0]
  have e1 : RH1E6S12_0279.sL.t = ((47133777111 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0279.sL]
  rw [e0, e1] at h
  exact h

theorem part_034_3 : RS5.BandZeros ((47124774316 : ℝ) / 65536) ((47133777111 : ℝ) / 65536) 254 := by
  have g0 := band_0278
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0279
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47124774316 : ℝ) / 65536) ((47133777111 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_034_3 <;> assumption
