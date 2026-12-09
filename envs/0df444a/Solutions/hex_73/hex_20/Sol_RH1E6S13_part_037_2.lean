-- Prove2me | solution 1 for RH1E6S13.part_037_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T22:36:51.733976+00:00
-- url     : https://prove2.me/submissions/62062d56-9b49-48f9-89e9-c02492ee58dd

import Definitions.hex_a4.hex_e3.Def_RH1E6S13_D037_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0300 : RS5.BandZeros ((50492507840 : ℝ) / 65536) ((50496979870 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0300.s0 RH1E6S13_0300.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0300.s0 RH1E6S13_0300.rest = RH1E6S13_0300.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0300.s0 :: RH1E6S13_0300.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0300.s0.t = ((50492507840 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0300.s0]
  have e1 : RH1E6S13_0300.sL.t = ((50496979870 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0300.sL]
  rw [e0, e1] at h
  exact h

theorem band_0301 : RS5.BandZeros ((50496979870 : ℝ) / 65536) ((50501425510 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0301.s0 RH1E6S13_0301.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0301.s0 RH1E6S13_0301.rest = RH1E6S13_0301.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0301.s0 :: RH1E6S13_0301.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0301.s0.t = ((50496979870 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0301.s0]
  have e1 : RH1E6S13_0301.sL.t = ((50501425510 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0301.sL]
  rw [e0, e1] at h
  exact h

theorem part_037_2 : RS5.BandZeros ((50492507840 : ℝ) / 65536) ((50501425510 : ℝ) / 65536) 254 := by
  have g0 := band_0300
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0301
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50492507840 : ℝ) / 65536) ((50501425510 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_037_2 <;> assumption
