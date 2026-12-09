-- Prove2me | solution 1 for RH1E6S05.part_077_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:20:41.172635+00:00
-- url     : https://prove2.me/submissions/13d0517b-9a27-48ba-8b4b-7ec62069e792

import Definitions.hex_fc.hex_fb.Def_RH1E6S05_D077_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0620 : RS5.BandZeros ((25887958952 : ℝ) / 65536) ((25892701355 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0620.s0 RH1E6S05_0620.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0620.s0 RH1E6S05_0620.rest = RH1E6S05_0620.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0620.s0 :: RH1E6S05_0620.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0620.s0.t = ((25887958952 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0620.s0]
  have e1 : RH1E6S05_0620.sL.t = ((25892701355 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0620.sL]
  rw [e0, e1] at h
  exact h

theorem band_0621 : RS5.BandZeros ((25892701355 : ℝ) / 65536) ((25897443679 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0621.s0 RH1E6S05_0621.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0621.s0 RH1E6S05_0621.rest = RH1E6S05_0621.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0621.s0 :: RH1E6S05_0621.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0621.s0.t = ((25892701355 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0621.s0]
  have e1 : RH1E6S05_0621.sL.t = ((25897443679 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0621.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_2 : RS5.BandZeros ((25887958952 : ℝ) / 65536) ((25897443679 : ℝ) / 65536) 254 := by
  have g0 := band_0620
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0621
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25887958952 : ℝ) / 65536) ((25897443679 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_077_2 <;> assumption
