-- Prove2me | solution 1 for RH1E6S07.part_086_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T03:51:10.638367+00:00
-- url     : https://prove2.me/submissions/a557e5be-f435-4a03-a565-ecefeb017956

import Definitions.hex_09.hex_08.Def_RH1E6S07_D086_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0694 : RS5.BandZeros ((32722428344 : ℝ) / 65536) ((32727036164 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0694.s0 RH1E6S07_0694.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0694.s0 RH1E6S07_0694.rest = RH1E6S07_0694.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0694.s0 :: RH1E6S07_0694.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0694.s0.t = ((32722428344 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0694.s0]
  have e1 : RH1E6S07_0694.sL.t = ((32727036164 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0694.sL]
  rw [e0, e1] at h
  exact h

theorem band_0695 : RS5.BandZeros ((32727036164 : ℝ) / 65536) ((32731670549 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0695.s0 RH1E6S07_0695.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0695.s0 RH1E6S07_0695.rest = RH1E6S07_0695.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0695.s0 :: RH1E6S07_0695.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0695.s0.t = ((32727036164 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0695.s0]
  have e1 : RH1E6S07_0695.sL.t = ((32731670549 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0695.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_3 : RS5.BandZeros ((32722428344 : ℝ) / 65536) ((32731670549 : ℝ) / 65536) 254 := by
  have g0 := band_0694
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0695
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32722428344 : ℝ) / 65536) ((32731670549 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_086_3 <;> assumption
