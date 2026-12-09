-- Prove2me | solution 1 for RH1E6S02.part_069_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:35:34.836848+00:00
-- url     : https://prove2.me/submissions/f202944c-c6ed-4e90-9c08-53c608dd5353

import Definitions.hex_06.hex_63.Def_RH1E6S02_D069_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0558 : RS5.BandZeros ((15894917273 : ℝ) / 65536) ((15899856957 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0558.s0 RH1E6S02_0558.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0558.s0 RH1E6S02_0558.rest = RH1E6S02_0558.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0558.s0 :: RH1E6S02_0558.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0558.s0.t = ((15894917273 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0558.s0]
  have e1 : RH1E6S02_0558.sL.t = ((15899856957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0558.sL]
  rw [e0, e1] at h
  exact h

theorem band_0559 : RS5.BandZeros ((15899856957 : ℝ) / 65536) ((15904787466 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0559.s0 RH1E6S02_0559.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0559.s0 RH1E6S02_0559.rest = RH1E6S02_0559.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0559.s0 :: RH1E6S02_0559.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0559.s0.t = ((15899856957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0559.s0]
  have e1 : RH1E6S02_0559.sL.t = ((15904787466 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0559.sL]
  rw [e0, e1] at h
  exact h

theorem part_069_3 : RS5.BandZeros ((15894917273 : ℝ) / 65536) ((15904787466 : ℝ) / 65536) 254 := by
  have g0 := band_0558
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0559
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15894917273 : ℝ) / 65536) ((15904787466 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_069_3 <;> assumption
