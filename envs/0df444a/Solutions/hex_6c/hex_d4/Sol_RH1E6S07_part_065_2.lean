-- Prove2me | solution 1 for RH1E6S07.part_065_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:01:12.163829+00:00
-- url     : https://prove2.me/submissions/c1160b57-7cfb-4150-8e74-a5949ad023fb

import Definitions.hex_80.hex_9c.Def_RH1E6S07_D065_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0524 : RS5.BandZeros ((31933627715 : ℝ) / 65536) ((31938290862 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0524.s0 RH1E6S07_0524.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0524.s0 RH1E6S07_0524.rest = RH1E6S07_0524.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0524.s0 :: RH1E6S07_0524.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0524.s0.t = ((31933627715 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0524.s0]
  have e1 : RH1E6S07_0524.sL.t = ((31938290862 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0524.sL]
  rw [e0, e1] at h
  exact h

theorem band_0525 : RS5.BandZeros ((31938290862 : ℝ) / 65536) ((31942932858 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0525.s0 RH1E6S07_0525.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0525.s0 RH1E6S07_0525.rest = RH1E6S07_0525.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0525.s0 :: RH1E6S07_0525.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0525.s0.t = ((31938290862 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0525.s0]
  have e1 : RH1E6S07_0525.sL.t = ((31942932858 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0525.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_2 : RS5.BandZeros ((31933627715 : ℝ) / 65536) ((31942932858 : ℝ) / 65536) 254 := by
  have g0 := band_0524
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0525
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31933627715 : ℝ) / 65536) ((31942932858 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_065_2 <;> assumption
