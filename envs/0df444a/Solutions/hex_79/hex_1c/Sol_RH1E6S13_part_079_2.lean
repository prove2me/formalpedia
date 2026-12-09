-- Prove2me | solution 1 for RH1E6S13.part_079_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:41:32.434841+00:00
-- url     : https://prove2.me/submissions/2984e9fd-1154-4d5e-8822-eb45ad50e5d4

import Definitions.hex_e8.hex_68.Def_RH1E6S13_D079_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0636 : RS5.BandZeros ((51990294954 : ℝ) / 65536) ((51994738328 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0636.s0 RH1E6S13_0636.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0636.s0 RH1E6S13_0636.rest = RH1E6S13_0636.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0636.s0 :: RH1E6S13_0636.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0636.s0.t = ((51990294954 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0636.s0]
  have e1 : RH1E6S13_0636.sL.t = ((51994738328 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0636.sL]
  rw [e0, e1] at h
  exact h

theorem band_0637 : RS5.BandZeros ((51994738328 : ℝ) / 65536) ((51999199197 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0637.s0 RH1E6S13_0637.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0637.s0 RH1E6S13_0637.rest = RH1E6S13_0637.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0637.s0 :: RH1E6S13_0637.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0637.s0.t = ((51994738328 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0637.s0]
  have e1 : RH1E6S13_0637.sL.t = ((51999199197 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0637.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_2 : RS5.BandZeros ((51990294954 : ℝ) / 65536) ((51999199197 : ℝ) / 65536) 254 := by
  have g0 := band_0636
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0637
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51990294954 : ℝ) / 65536) ((51999199197 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_079_2 <;> assumption
