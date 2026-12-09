-- Prove2me | solution 1 for RH1E6S15.part_017_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:48:57.549057+00:00
-- url     : https://prove2.me/submissions/d9574a41-aeb6-4610-9b66-b7209ddf7ec3

import Definitions.hex_37.hex_28.Def_RH1E6S15_D017_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0140 : RS5.BandZeros ((56324933314 : ℝ) / 65536) ((56329363781 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0140.s0 RH1E6S15_0140.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0140.s0 RH1E6S15_0140.rest = RH1E6S15_0140.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0140.s0 :: RH1E6S15_0140.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0140.s0.t = ((56324933314 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0140.s0]
  have e1 : RH1E6S15_0140.sL.t = ((56329363781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0140.sL]
  rw [e0, e1] at h
  exact h

theorem band_0141 : RS5.BandZeros ((56329363781 : ℝ) / 65536) ((56333779829 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0141.s0 RH1E6S15_0141.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0141.s0 RH1E6S15_0141.rest = RH1E6S15_0141.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0141.s0 :: RH1E6S15_0141.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0141.s0.t = ((56329363781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0141.s0]
  have e1 : RH1E6S15_0141.sL.t = ((56333779829 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0141.sL]
  rw [e0, e1] at h
  exact h

theorem part_017_2 : RS5.BandZeros ((56324933314 : ℝ) / 65536) ((56333779829 : ℝ) / 65536) 254 := by
  have g0 := band_0140
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0141
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56324933314 : ℝ) / 65536) ((56333779829 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_017_2 <;> assumption
