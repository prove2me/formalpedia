-- Prove2me | solution 1 for RH1E6S13.part_085_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:01:48.649798+00:00
-- url     : https://prove2.me/submissions/a0a3b786-fed6-453c-a384-e7c8b44322ed

import Definitions.hex_cc.hex_aa.Def_RH1E6S13_D085_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0682 : RS5.BandZeros ((52195059746 : ℝ) / 65536) ((52199510394 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0682.s0 RH1E6S13_0682.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0682.s0 RH1E6S13_0682.rest = RH1E6S13_0682.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0682.s0 :: RH1E6S13_0682.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0682.s0.t = ((52195059746 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0682.s0]
  have e1 : RH1E6S13_0682.sL.t = ((52199510394 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0682.sL]
  rw [e0, e1] at h
  exact h

theorem band_0683 : RS5.BandZeros ((52199510394 : ℝ) / 65536) ((52203952249 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0683.s0 RH1E6S13_0683.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0683.s0 RH1E6S13_0683.rest = RH1E6S13_0683.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0683.s0 :: RH1E6S13_0683.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0683.s0.t = ((52199510394 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0683.s0]
  have e1 : RH1E6S13_0683.sL.t = ((52203952249 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0683.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_1 : RS5.BandZeros ((52195059746 : ℝ) / 65536) ((52203952249 : ℝ) / 65536) 254 := by
  have g0 := band_0682
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0683
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52195059746 : ℝ) / 65536) ((52203952249 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_085_1 <;> assumption
