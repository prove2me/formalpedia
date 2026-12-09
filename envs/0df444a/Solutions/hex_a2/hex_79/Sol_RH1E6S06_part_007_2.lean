-- Prove2me | solution 1 for RH1E6S06.part_007_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:32:46.579948+00:00
-- url     : https://prove2.me/submissions/8288df4a-9bf8-4845-8fba-5173d72bd82d

import Definitions.hex_ac.hex_e9.Def_RH1E6S06_D007_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0060 : RS5.BandZeros ((26497945321 : ℝ) / 65536) ((26502654176 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0060.s0 RH1E6S06_0060.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0060.s0 RH1E6S06_0060.rest = RH1E6S06_0060.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0060.s0 :: RH1E6S06_0060.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0060.s0.t = ((26497945321 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0060.s0]
  have e1 : RH1E6S06_0060.sL.t = ((26502654176 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0060.sL]
  rw [e0, e1] at h
  exact h

theorem band_0061 : RS5.BandZeros ((26502654176 : ℝ) / 65536) ((26507382054 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0061.s0 RH1E6S06_0061.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0061.s0 RH1E6S06_0061.rest = RH1E6S06_0061.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0061.s0 :: RH1E6S06_0061.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0061.s0.t = ((26502654176 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0061.s0]
  have e1 : RH1E6S06_0061.sL.t = ((26507382054 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0061.sL]
  rw [e0, e1] at h
  exact h

theorem part_007_2 : RS5.BandZeros ((26497945321 : ℝ) / 65536) ((26507382054 : ℝ) / 65536) 254 := by
  have g0 := band_0060
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0061
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26497945321 : ℝ) / 65536) ((26507382054 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_007_2 <;> assumption
