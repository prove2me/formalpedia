-- Prove2me | solution 1 for RH1E6S13.part_058_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:14:10.670838+00:00
-- url     : https://prove2.me/submissions/e5ce983c-589c-479e-bd47-2d6cb03bdfa4

import Definitions.hex_3e.hex_c1.Def_RH1E6S13_D058_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0466 : RS5.BandZeros ((51232965676 : ℝ) / 65536) ((51237405832 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0466.s0 RH1E6S13_0466.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0466.s0 RH1E6S13_0466.rest = RH1E6S13_0466.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0466.s0 :: RH1E6S13_0466.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0466.s0.t = ((51232965676 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0466.s0]
  have e1 : RH1E6S13_0466.sL.t = ((51237405832 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0466.sL]
  rw [e0, e1] at h
  exact h

theorem band_0467 : RS5.BandZeros ((51237405832 : ℝ) / 65536) ((51241872280 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0467.s0 RH1E6S13_0467.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0467.s0 RH1E6S13_0467.rest = RH1E6S13_0467.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0467.s0 :: RH1E6S13_0467.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0467.s0.t = ((51237405832 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0467.s0]
  have e1 : RH1E6S13_0467.sL.t = ((51241872280 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0467.sL]
  rw [e0, e1] at h
  exact h

theorem part_058_1 : RS5.BandZeros ((51232965676 : ℝ) / 65536) ((51241872280 : ℝ) / 65536) 254 := by
  have g0 := band_0466
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0467
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51232965676 : ℝ) / 65536) ((51241872280 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_058_1 <;> assumption
