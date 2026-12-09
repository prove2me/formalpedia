-- Prove2me | solution 1 for RH1E6S00.part_000_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T20:53:07.430757+00:00
-- url     : https://prove2.me/submissions/af3e6df0-9f3e-42d6-8b0e-2205bf3440de

import Definitions.hex_86.hex_a0.Def_RH1E6S00_D000_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0006 : RS5.BandZeros ((6586041604 : ℝ) / 65536) ((6591443801 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0006.s0 RH1E6S00_0006.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0006.s0 RH1E6S00_0006.rest = RH1E6S00_0006.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0006.s0 :: RH1E6S00_0006.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0006.s0.t = ((6586041604 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0006.s0]
  have e1 : RH1E6S00_0006.sL.t = ((6591443801 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0006.sL]
  rw [e0, e1] at h
  exact h

theorem band_0007 : RS5.BandZeros ((6591443801 : ℝ) / 65536) ((6596845540 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0007.s0 RH1E6S00_0007.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0007.s0 RH1E6S00_0007.rest = RH1E6S00_0007.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0007.s0 :: RH1E6S00_0007.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0007.s0.t = ((6591443801 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0007.s0]
  have e1 : RH1E6S00_0007.sL.t = ((6596845540 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0007.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_3 : RS5.BandZeros ((6586041604 : ℝ) / 65536) ((6596845540 : ℝ) / 65536) 254 := by
  have g0 := band_0006
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0007
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((6586041604 : ℝ) / 65536) ((6596845540 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_000_3 <;> assumption
