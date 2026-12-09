-- Prove2me | solution 1 for RH1E6S14.part_022_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:46:56.405917+00:00
-- url     : https://prove2.me/submissions/02ff5af5-aa66-4801-8945-7db4f1ff0f35

import Definitions.hex_29.hex_85.Def_RH1E6S14_D022_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0180 : RS5.BandZeros ((53229087445 : ℝ) / 65536) ((53233530352 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0180.s0 RH1E6S14_0180.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0180.s0 RH1E6S14_0180.rest = RH1E6S14_0180.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0180.s0 :: RH1E6S14_0180.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0180.s0.t = ((53229087445 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0180.s0]
  have e1 : RH1E6S14_0180.sL.t = ((53233530352 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0180.sL]
  rw [e0, e1] at h
  exact h

theorem band_0181 : RS5.BandZeros ((53233530352 : ℝ) / 65536) ((53237975066 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0181.s0 RH1E6S14_0181.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0181.s0 RH1E6S14_0181.rest = RH1E6S14_0181.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0181.s0 :: RH1E6S14_0181.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0181.s0.t = ((53233530352 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0181.s0]
  have e1 : RH1E6S14_0181.sL.t = ((53237975066 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0181.sL]
  rw [e0, e1] at h
  exact h

theorem part_022_2 : RS5.BandZeros ((53229087445 : ℝ) / 65536) ((53237975066 : ℝ) / 65536) 254 := by
  have g0 := band_0180
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0181
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53229087445 : ℝ) / 65536) ((53237975066 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_022_2 <;> assumption
