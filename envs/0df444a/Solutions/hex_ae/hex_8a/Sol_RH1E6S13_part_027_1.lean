-- Prove2me | solution 1 for RH1E6S13.part_027_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:52:16.305323+00:00
-- url     : https://prove2.me/submissions/608c2d19-e060-4bc3-bb9f-6dd8d024afe2

import Definitions.hex_3d.hex_f5.Def_RH1E6S13_D027_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0218 : RS5.BandZeros ((50126406856 : ℝ) / 65536) ((50130881666 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0218.s0 RH1E6S13_0218.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0218.s0 RH1E6S13_0218.rest = RH1E6S13_0218.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0218.s0 :: RH1E6S13_0218.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0218.s0.t = ((50126406856 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0218.s0]
  have e1 : RH1E6S13_0218.sL.t = ((50130881666 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0218.sL]
  rw [e0, e1] at h
  exact h

theorem band_0219 : RS5.BandZeros ((50130881666 : ℝ) / 65536) ((50135330067 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0219.s0 RH1E6S13_0219.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0219.s0 RH1E6S13_0219.rest = RH1E6S13_0219.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0219.s0 :: RH1E6S13_0219.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0219.s0.t = ((50130881666 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0219.s0]
  have e1 : RH1E6S13_0219.sL.t = ((50135330067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0219.sL]
  rw [e0, e1] at h
  exact h

theorem part_027_1 : RS5.BandZeros ((50126406856 : ℝ) / 65536) ((50135330067 : ℝ) / 65536) 254 := by
  have g0 := band_0218
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0219
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50126406856 : ℝ) / 65536) ((50135330067 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_027_1 <;> assumption
