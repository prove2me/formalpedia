-- Prove2me | solution 1 for RH1E6S17.part_060_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:57:54.281916+00:00
-- url     : https://prove2.me/submissions/6d573e81-d23c-4395-b06c-451964d15923

import Definitions.hex_07.hex_6b.Def_RH1E6S17_D060_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0484 : RS5.BandZeros ((64378506031 : ℝ) / 65536) ((64382844182 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0484.s0 RH1E6S17_0484.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0484.s0 RH1E6S17_0484.rest = RH1E6S17_0484.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0484.s0 :: RH1E6S17_0484.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0484.s0.t = ((64378506031 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0484.s0]
  have e1 : RH1E6S17_0484.sL.t = ((64382844182 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0484.sL]
  rw [e0, e1] at h
  exact h

theorem band_0485 : RS5.BandZeros ((64382844182 : ℝ) / 65536) ((64387233953 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0485.s0 RH1E6S17_0485.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0485.s0 RH1E6S17_0485.rest = RH1E6S17_0485.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0485.s0 :: RH1E6S17_0485.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0485.s0.t = ((64382844182 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0485.s0]
  have e1 : RH1E6S17_0485.sL.t = ((64387233953 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0485.sL]
  rw [e0, e1] at h
  exact h

theorem part_060_2 : RS5.BandZeros ((64378506031 : ℝ) / 65536) ((64387233953 : ℝ) / 65536) 254 := by
  have g0 := band_0484
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0485
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64378506031 : ℝ) / 65536) ((64387233953 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_060_2 <;> assumption
