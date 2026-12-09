-- Prove2me | solution 1 for RH1E6S12.part_087_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:33:26.852489+00:00
-- url     : https://prove2.me/submissions/a847e5de-8c84-44a7-839e-777520a438ba

import Definitions.hex_07.hex_47.Def_RH1E6S12_D087_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0696 : RS5.BandZeros ((48998326462 : ℝ) / 65536) ((49002822631 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0696.s0 RH1E6S12_0696.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0696.s0 RH1E6S12_0696.rest = RH1E6S12_0696.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0696.s0 :: RH1E6S12_0696.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0696.s0.t = ((48998326462 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0696.s0]
  have e1 : RH1E6S12_0696.sL.t = ((49002822631 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0696.sL]
  rw [e0, e1] at h
  exact h

theorem band_0697 : RS5.BandZeros ((49002822631 : ℝ) / 65536) ((49007275859 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0697.s0 RH1E6S12_0697.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0697.s0 RH1E6S12_0697.rest = RH1E6S12_0697.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0697.s0 :: RH1E6S12_0697.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0697.s0.t = ((49002822631 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0697.s0]
  have e1 : RH1E6S12_0697.sL.t = ((49007275859 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0697.sL]
  rw [e0, e1] at h
  exact h

theorem part_087_0 : RS5.BandZeros ((48998326462 : ℝ) / 65536) ((49007275859 : ℝ) / 65536) 254 := by
  have g0 := band_0696
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0697
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48998326462 : ℝ) / 65536) ((49007275859 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_087_0 <;> assumption
