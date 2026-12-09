-- Prove2me | solution 1 for RH1E6S07.part_065_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:58:08.339352+00:00
-- url     : https://prove2.me/submissions/6b39d841-5d68-4126-aaec-8055e8318c1b

import Definitions.hex_f5.hex_61.Def_RH1E6S07_D065_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0522 : RS5.BandZeros ((31924331343 : ℝ) / 65536) ((31928982794 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0522.s0 RH1E6S07_0522.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0522.s0 RH1E6S07_0522.rest = RH1E6S07_0522.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0522.s0 :: RH1E6S07_0522.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0522.s0.t = ((31924331343 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0522.s0]
  have e1 : RH1E6S07_0522.sL.t = ((31928982794 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0522.sL]
  rw [e0, e1] at h
  exact h

theorem band_0523 : RS5.BandZeros ((31928982794 : ℝ) / 65536) ((31933627715 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0523.s0 RH1E6S07_0523.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0523.s0 RH1E6S07_0523.rest = RH1E6S07_0523.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0523.s0 :: RH1E6S07_0523.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0523.s0.t = ((31928982794 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0523.s0]
  have e1 : RH1E6S07_0523.sL.t = ((31933627715 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0523.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_1 : RS5.BandZeros ((31924331343 : ℝ) / 65536) ((31933627715 : ℝ) / 65536) 254 := by
  have g0 := band_0522
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0523
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31924331343 : ℝ) / 65536) ((31933627715 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_065_1 <;> assumption
