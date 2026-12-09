-- Prove2me | solution 1 for RH1E6S04.part_004_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:33:28.906018+00:00
-- url     : https://prove2.me/submissions/ecbe2c44-b605-414c-b206-50e693e9dfc0

import Definitions.hex_96.hex_d2.Def_RH1E6S04_D004_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0036 : RS5.BandZeros ((19835470537 : ℝ) / 65536) ((19840310958 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0036.s0 RH1E6S04_0036.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0036.s0 RH1E6S04_0036.rest = RH1E6S04_0036.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0036.s0 :: RH1E6S04_0036.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0036.s0.t = ((19835470537 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0036.s0]
  have e1 : RH1E6S04_0036.sL.t = ((19840310958 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0036.sL]
  rw [e0, e1] at h
  exact h

theorem band_0037 : RS5.BandZeros ((19840310958 : ℝ) / 65536) ((19845160816 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0037.s0 RH1E6S04_0037.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0037.s0 RH1E6S04_0037.rest = RH1E6S04_0037.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0037.s0 :: RH1E6S04_0037.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0037.s0.t = ((19840310958 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0037.s0]
  have e1 : RH1E6S04_0037.sL.t = ((19845160816 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0037.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_2 : RS5.BandZeros ((19835470537 : ℝ) / 65536) ((19845160816 : ℝ) / 65536) 254 := by
  have g0 := band_0036
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0037
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19835470537 : ℝ) / 65536) ((19845160816 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_004_2 <;> assumption
