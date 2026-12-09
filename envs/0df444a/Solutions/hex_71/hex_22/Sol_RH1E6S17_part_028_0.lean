-- Prove2me | solution 1 for RH1E6S17.part_028_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:05:55.535707+00:00
-- url     : https://prove2.me/submissions/2da7f7a7-b7d2-49d2-8ced-8c7202e2c1c3

import Definitions.hex_88.hex_08.Def_RH1E6S17_D028_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0224 : RS5.BandZeros ((63240768910 : ℝ) / 65536) ((63245148020 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0224.s0 RH1E6S17_0224.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0224.s0 RH1E6S17_0224.rest = RH1E6S17_0224.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0224.s0 :: RH1E6S17_0224.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0224.s0.t = ((63240768910 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0224.s0]
  have e1 : RH1E6S17_0224.sL.t = ((63245148020 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0224.sL]
  rw [e0, e1] at h
  exact h

theorem band_0225 : RS5.BandZeros ((63245148020 : ℝ) / 65536) ((63249527104 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0225.s0 RH1E6S17_0225.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0225.s0 RH1E6S17_0225.rest = RH1E6S17_0225.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0225.s0 :: RH1E6S17_0225.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0225.s0.t = ((63245148020 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0225.s0]
  have e1 : RH1E6S17_0225.sL.t = ((63249527104 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0225.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_0 : RS5.BandZeros ((63240768910 : ℝ) / 65536) ((63249527104 : ℝ) / 65536) 254 := by
  have g0 := band_0224
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0225
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63240768910 : ℝ) / 65536) ((63249527104 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_028_0 <;> assumption
