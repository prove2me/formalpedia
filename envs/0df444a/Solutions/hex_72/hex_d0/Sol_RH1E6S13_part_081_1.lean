-- Prove2me | solution 1 for RH1E6S13.part_081_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:47:22.147421+00:00
-- url     : https://prove2.me/submissions/a582bc85-d926-488e-936a-588a141f33df

import Definitions.hex_50.hex_d9.Def_RH1E6S13_D081_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0650 : RS5.BandZeros ((52052621928 : ℝ) / 65536) ((52057073612 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0650.s0 RH1E6S13_0650.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0650.s0 RH1E6S13_0650.rest = RH1E6S13_0650.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0650.s0 :: RH1E6S13_0650.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0650.s0.t = ((52052621928 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0650.s0]
  have e1 : RH1E6S13_0650.sL.t = ((52057073612 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0650.sL]
  rw [e0, e1] at h
  exact h

theorem band_0651 : RS5.BandZeros ((52057073612 : ℝ) / 65536) ((52061516500 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0651.s0 RH1E6S13_0651.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0651.s0 RH1E6S13_0651.rest = RH1E6S13_0651.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0651.s0 :: RH1E6S13_0651.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0651.s0.t = ((52057073612 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0651.s0]
  have e1 : RH1E6S13_0651.sL.t = ((52061516500 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0651.sL]
  rw [e0, e1] at h
  exact h

theorem part_081_1 : RS5.BandZeros ((52052621928 : ℝ) / 65536) ((52061516500 : ℝ) / 65536) 254 := by
  have g0 := band_0650
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0651
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52052621928 : ℝ) / 65536) ((52061516500 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_081_1 <;> assumption
