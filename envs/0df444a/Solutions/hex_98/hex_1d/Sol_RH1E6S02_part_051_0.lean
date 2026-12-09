-- Prove2me | solution 1 for RH1E6S02.part_051_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:56:26.835979+00:00
-- url     : https://prove2.me/submissions/305343fb-5caf-47b7-b766-edef058f5386

import Definitions.hex_46.hex_d9.Def_RH1E6S02_D051_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0408 : RS5.BandZeros ((15150480448 : ℝ) / 65536) ((15155444064 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0408.s0 RH1E6S02_0408.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0408.s0 RH1E6S02_0408.rest = RH1E6S02_0408.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0408.s0 :: RH1E6S02_0408.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0408.s0.t = ((15150480448 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0408.s0]
  have e1 : RH1E6S02_0408.sL.t = ((15155444064 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0408.sL]
  rw [e0, e1] at h
  exact h

theorem band_0409 : RS5.BandZeros ((15155444064 : ℝ) / 65536) ((15160409204 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0409.s0 RH1E6S02_0409.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0409.s0 RH1E6S02_0409.rest = RH1E6S02_0409.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0409.s0 :: RH1E6S02_0409.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0409.s0.t = ((15155444064 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0409.s0]
  have e1 : RH1E6S02_0409.sL.t = ((15160409204 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0409.sL]
  rw [e0, e1] at h
  exact h

theorem part_051_0 : RS5.BandZeros ((15150480448 : ℝ) / 65536) ((15160409204 : ℝ) / 65536) 254 := by
  have g0 := band_0408
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0409
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15150480448 : ℝ) / 65536) ((15160409204 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_051_0 <;> assumption
