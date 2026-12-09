-- Prove2me | solution 1 for RH1E6S13.part_081_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:47:24.204648+00:00
-- url     : https://prove2.me/submissions/2f3344b7-748f-4bbd-be59-0bdb639d9362

import Definitions.hex_f5.hex_59.Def_RH1E6S13_D081_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0652 : RS5.BandZeros ((52061516500 : ℝ) / 65536) ((52065968119 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0652.s0 RH1E6S13_0652.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0652.s0 RH1E6S13_0652.rest = RH1E6S13_0652.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0652.s0 :: RH1E6S13_0652.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0652.s0.t = ((52061516500 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0652.s0]
  have e1 : RH1E6S13_0652.sL.t = ((52065968119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0652.sL]
  rw [e0, e1] at h
  exact h

theorem band_0653 : RS5.BandZeros ((52065968119 : ℝ) / 65536) ((52070428468 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0653.s0 RH1E6S13_0653.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0653.s0 RH1E6S13_0653.rest = RH1E6S13_0653.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0653.s0 :: RH1E6S13_0653.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0653.s0.t = ((52065968119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0653.s0]
  have e1 : RH1E6S13_0653.sL.t = ((52070428468 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0653.sL]
  rw [e0, e1] at h
  exact h

theorem part_081_2 : RS5.BandZeros ((52061516500 : ℝ) / 65536) ((52070428468 : ℝ) / 65536) 254 := by
  have g0 := band_0652
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0653
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52061516500 : ℝ) / 65536) ((52070428468 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_081_2 <;> assumption
