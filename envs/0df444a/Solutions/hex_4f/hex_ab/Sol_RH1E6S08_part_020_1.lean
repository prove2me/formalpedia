-- Prove2me | solution 1 for RH1E6S08.part_020_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:51:49.417583+00:00
-- url     : https://prove2.me/submissions/5be4c63a-9448-422e-856c-239565ad5163

import Definitions.hex_b3.hex_d3.Def_RH1E6S08_D020_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0162 : RS5.BandZeros ((33518016035 : ℝ) / 65536) ((33522662068 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0162.s0 RH1E6S08_0162.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0162.s0 RH1E6S08_0162.rest = RH1E6S08_0162.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0162.s0 :: RH1E6S08_0162.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0162.s0.t = ((33518016035 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0162.s0]
  have e1 : RH1E6S08_0162.sL.t = ((33522662068 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0162.sL]
  rw [e0, e1] at h
  exact h

theorem band_0163 : RS5.BandZeros ((33522662068 : ℝ) / 65536) ((33527264711 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0163.s0 RH1E6S08_0163.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0163.s0 RH1E6S08_0163.rest = RH1E6S08_0163.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0163.s0 :: RH1E6S08_0163.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0163.s0.t = ((33522662068 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0163.s0]
  have e1 : RH1E6S08_0163.sL.t = ((33527264711 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0163.sL]
  rw [e0, e1] at h
  exact h

theorem part_020_1 : RS5.BandZeros ((33518016035 : ℝ) / 65536) ((33527264711 : ℝ) / 65536) 254 := by
  have g0 := band_0162
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0163
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33518016035 : ℝ) / 65536) ((33527264711 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_020_1 <;> assumption
