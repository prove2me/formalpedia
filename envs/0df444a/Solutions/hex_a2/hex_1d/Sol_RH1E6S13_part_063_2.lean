-- Prove2me | solution 1 for RH1E6S13.part_063_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:33:52.127335+00:00
-- url     : https://prove2.me/submissions/82537a57-ed99-41b0-87e1-dd8192e261d6

import Definitions.hex_72.hex_08.Def_RH1E6S13_D063_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0508 : RS5.BandZeros ((51420152140 : ℝ) / 65536) ((51424608460 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0508.s0 RH1E6S13_0508.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0508.s0 RH1E6S13_0508.rest = RH1E6S13_0508.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0508.s0 :: RH1E6S13_0508.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0508.s0.t = ((51420152140 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0508.s0]
  have e1 : RH1E6S13_0508.sL.t = ((51424608460 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0508.sL]
  rw [e0, e1] at h
  exact h

theorem band_0509 : RS5.BandZeros ((51424608460 : ℝ) / 65536) ((51429073521 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0509.s0 RH1E6S13_0509.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0509.s0 RH1E6S13_0509.rest = RH1E6S13_0509.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0509.s0 :: RH1E6S13_0509.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0509.s0.t = ((51424608460 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0509.s0]
  have e1 : RH1E6S13_0509.sL.t = ((51429073521 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0509.sL]
  rw [e0, e1] at h
  exact h

theorem part_063_2 : RS5.BandZeros ((51420152140 : ℝ) / 65536) ((51429073521 : ℝ) / 65536) 254 := by
  have g0 := band_0508
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0509
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51420152140 : ℝ) / 65536) ((51429073521 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_063_2 <;> assumption
