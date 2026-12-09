-- Prove2me | solution 1 for RH1E6S05.part_080_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:28:16.698456+00:00
-- url     : https://prove2.me/submissions/de344851-dd5f-4979-8717-9faf2baad766

import Definitions.hex_ef.hex_e6.Def_RH1E6S05_D080_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0644 : RS5.BandZeros ((26001531429 : ℝ) / 65536) ((26006262640 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0644.s0 RH1E6S05_0644.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0644.s0 RH1E6S05_0644.rest = RH1E6S05_0644.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0644.s0 :: RH1E6S05_0644.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0644.s0.t = ((26001531429 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0644.s0]
  have e1 : RH1E6S05_0644.sL.t = ((26006262640 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0644.sL]
  rw [e0, e1] at h
  exact h

theorem band_0645 : RS5.BandZeros ((26006262640 : ℝ) / 65536) ((26011012400 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0645.s0 RH1E6S05_0645.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0645.s0 RH1E6S05_0645.rest = RH1E6S05_0645.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0645.s0 :: RH1E6S05_0645.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0645.s0.t = ((26006262640 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0645.s0]
  have e1 : RH1E6S05_0645.sL.t = ((26011012400 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0645.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_2 : RS5.BandZeros ((26001531429 : ℝ) / 65536) ((26011012400 : ℝ) / 65536) 254 := by
  have g0 := band_0644
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0645
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((26001531429 : ℝ) / 65536) ((26011012400 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_080_2 <;> assumption
