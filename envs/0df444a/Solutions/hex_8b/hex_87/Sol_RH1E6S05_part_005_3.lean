-- Prove2me | solution 1 for RH1E6S05.part_005_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:20:47.912174+00:00
-- url     : https://prove2.me/submissions/a4b3f76f-360f-48fe-830b-f3abac6fb26d

import Definitions.hex_73.hex_2d.Def_RH1E6S05_D005_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0046 : RS5.BandZeros ((23157639624 : ℝ) / 65536) ((23162420934 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0046.s0 RH1E6S05_0046.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0046.s0 RH1E6S05_0046.rest = RH1E6S05_0046.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0046.s0 :: RH1E6S05_0046.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0046.s0.t = ((23157639624 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0046.s0]
  have e1 : RH1E6S05_0046.sL.t = ((23162420934 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0046.sL]
  rw [e0, e1] at h
  exact h

theorem band_0047 : RS5.BandZeros ((23162420934 : ℝ) / 65536) ((23167183331 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0047.s0 RH1E6S05_0047.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0047.s0 RH1E6S05_0047.rest = RH1E6S05_0047.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0047.s0 :: RH1E6S05_0047.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0047.s0.t = ((23162420934 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0047.s0]
  have e1 : RH1E6S05_0047.sL.t = ((23167183331 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0047.sL]
  rw [e0, e1] at h
  exact h

theorem part_005_3 : RS5.BandZeros ((23157639624 : ℝ) / 65536) ((23167183331 : ℝ) / 65536) 254 := by
  have g0 := band_0046
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0047
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23157639624 : ℝ) / 65536) ((23167183331 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_005_3 <;> assumption
