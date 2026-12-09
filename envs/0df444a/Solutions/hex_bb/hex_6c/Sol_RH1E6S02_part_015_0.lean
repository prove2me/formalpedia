-- Prove2me | solution 1 for RH1E6S02.part_015_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:39:24.939103+00:00
-- url     : https://prove2.me/submissions/a06f5f37-6783-4ba6-98c4-ca9bab93324f

import Definitions.hex_e6.hex_5b.Def_RH1E6S02_D015_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0120 : RS5.BandZeros ((13711161591 : ℝ) / 65536) ((13716159992 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0120.s0 RH1E6S02_0120.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0120.s0 RH1E6S02_0120.rest = RH1E6S02_0120.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0120.s0 :: RH1E6S02_0120.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0120.s0.t = ((13711161591 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0120.s0]
  have e1 : RH1E6S02_0120.sL.t = ((13716159992 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0120.sL]
  rw [e0, e1] at h
  exact h

theorem band_0121 : RS5.BandZeros ((13716159992 : ℝ) / 65536) ((13721191157 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0121.s0 RH1E6S02_0121.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0121.s0 RH1E6S02_0121.rest = RH1E6S02_0121.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0121.s0 :: RH1E6S02_0121.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0121.s0.t = ((13716159992 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0121.s0]
  have e1 : RH1E6S02_0121.sL.t = ((13721191157 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0121.sL]
  rw [e0, e1] at h
  exact h

theorem part_015_0 : RS5.BandZeros ((13711161591 : ℝ) / 65536) ((13721191157 : ℝ) / 65536) 254 := by
  have g0 := band_0120
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0121
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13711161591 : ℝ) / 65536) ((13721191157 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_015_0 <;> assumption
