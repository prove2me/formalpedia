-- Prove2me | solution 1 for RH1E6S14.part_077_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:53:06.580246+00:00
-- url     : https://prove2.me/submissions/53cbb2a1-f767-4bc0-993a-67e2da6ea6ed

import Definitions.hex_9b.hex_e0.Def_RH1E6S14_D077_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0622 : RS5.BandZeros ((55189987655 : ℝ) / 65536) ((55194414376 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0622.s0 RH1E6S14_0622.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0622.s0 RH1E6S14_0622.rest = RH1E6S14_0622.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0622.s0 :: RH1E6S14_0622.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0622.s0.t = ((55189987655 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0622.s0]
  have e1 : RH1E6S14_0622.sL.t = ((55194414376 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0622.sL]
  rw [e0, e1] at h
  exact h

theorem band_0623 : RS5.BandZeros ((55194414376 : ℝ) / 65536) ((55198855576 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0623.s0 RH1E6S14_0623.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0623.s0 RH1E6S14_0623.rest = RH1E6S14_0623.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0623.s0 :: RH1E6S14_0623.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0623.s0.t = ((55194414376 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0623.s0]
  have e1 : RH1E6S14_0623.sL.t = ((55198855576 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0623.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_3 : RS5.BandZeros ((55189987655 : ℝ) / 65536) ((55198855576 : ℝ) / 65536) 254 := by
  have g0 := band_0622
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0623
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55189987655 : ℝ) / 65536) ((55198855576 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_077_3 <;> assumption
