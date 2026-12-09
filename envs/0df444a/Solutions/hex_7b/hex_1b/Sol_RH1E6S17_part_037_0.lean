-- Prove2me | solution 1 for RH1E6S17.part_037_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:38:52.148821+00:00
-- url     : https://prove2.me/submissions/6cbb08ff-81a3-4fed-9479-8f5371a54a37

import Definitions.hex_f1.hex_8d.Def_RH1E6S17_D037_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0296 : RS5.BandZeros ((63555982799 : ℝ) / 65536) ((63560385936 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0296.s0 RH1E6S17_0296.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0296.s0 RH1E6S17_0296.rest = RH1E6S17_0296.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0296.s0 :: RH1E6S17_0296.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0296.s0.t = ((63555982799 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0296.s0]
  have e1 : RH1E6S17_0296.sL.t = ((63560385936 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0296.sL]
  rw [e0, e1] at h
  exact h

theorem band_0297 : RS5.BandZeros ((63560385936 : ℝ) / 65536) ((63564754581 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0297.s0 RH1E6S17_0297.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0297.s0 RH1E6S17_0297.rest = RH1E6S17_0297.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0297.s0 :: RH1E6S17_0297.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0297.s0.t = ((63560385936 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0297.s0]
  have e1 : RH1E6S17_0297.sL.t = ((63564754581 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0297.sL]
  rw [e0, e1] at h
  exact h

theorem part_037_0 : RS5.BandZeros ((63555982799 : ℝ) / 65536) ((63564754581 : ℝ) / 65536) 254 := by
  have g0 := band_0296
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0297
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63555982799 : ℝ) / 65536) ((63564754581 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_037_0 <;> assumption
