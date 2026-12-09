-- Prove2me | solution 1 for RH1E6S06.part_002_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:20:05.049038+00:00
-- url     : https://prove2.me/submissions/66b3aa6f-4eda-4b7f-91e1-0b1f319e5766

import Definitions.hex_d3.hex_6d.Def_RH1E6S06_D002_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0018 : RS5.BandZeros ((26299484624 : ℝ) / 65536) ((26304226143 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0018.s0 RH1E6S06_0018.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0018.s0 RH1E6S06_0018.rest = RH1E6S06_0018.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0018.s0 :: RH1E6S06_0018.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0018.s0.t = ((26299484624 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0018.s0]
  have e1 : RH1E6S06_0018.sL.t = ((26304226143 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0018.sL]
  rw [e0, e1] at h
  exact h

theorem band_0019 : RS5.BandZeros ((26304226143 : ℝ) / 65536) ((26308958720 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0019.s0 RH1E6S06_0019.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0019.s0 RH1E6S06_0019.rest = RH1E6S06_0019.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0019.s0 :: RH1E6S06_0019.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0019.s0.t = ((26304226143 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0019.s0]
  have e1 : RH1E6S06_0019.sL.t = ((26308958720 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0019.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_1 : RS5.BandZeros ((26299484624 : ℝ) / 65536) ((26308958720 : ℝ) / 65536) 254 := by
  have g0 := band_0018
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0019
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26299484624 : ℝ) / 65536) ((26308958720 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_002_1 <;> assumption
