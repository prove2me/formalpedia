-- Prove2me | solution 1 for RH1E6S03.part_041_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:45:16.042981+00:00
-- url     : https://prove2.me/submissions/2bb4437f-eaca-4fde-bf7e-412edfe795c9

import Definitions.hex_4a.hex_ea.Def_RH1E6S03_D041_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0330 : RS5.BandZeros ((18006038437 : ℝ) / 65536) ((18010951584 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0330.s0 RH1E6S03_0330.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0330.s0 RH1E6S03_0330.rest = RH1E6S03_0330.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0330.s0 :: RH1E6S03_0330.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0330.s0.t = ((18006038437 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0330.s0]
  have e1 : RH1E6S03_0330.sL.t = ((18010951584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0330.sL]
  rw [e0, e1] at h
  exact h

theorem band_0331 : RS5.BandZeros ((18010951584 : ℝ) / 65536) ((18015835707 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0331.s0 RH1E6S03_0331.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0331.s0 RH1E6S03_0331.rest = RH1E6S03_0331.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0331.s0 :: RH1E6S03_0331.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0331.s0.t = ((18010951584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0331.s0]
  have e1 : RH1E6S03_0331.sL.t = ((18015835707 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0331.sL]
  rw [e0, e1] at h
  exact h

theorem part_041_1 : RS5.BandZeros ((18006038437 : ℝ) / 65536) ((18015835707 : ℝ) / 65536) 254 := by
  have g0 := band_0330
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0331
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18006038437 : ℝ) / 65536) ((18015835707 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_041_1 <;> assumption
