-- Prove2me | solution 1 for RH1E6S10.part_003_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:11:23.662547+00:00
-- url     : https://prove2.me/submissions/d0fa8c1a-5e14-4143-b94f-ad1e8f5aabff

import Definitions.hex_03.hex_13.Def_RH1E6S10_D003_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0026 : RS5.BandZeros ((39440190223 : ℝ) / 65536) ((39444740618 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0026.s0 RH1E6S10_0026.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0026.s0 RH1E6S10_0026.rest = RH1E6S10_0026.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0026.s0 :: RH1E6S10_0026.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0026.s0.t = ((39440190223 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0026.s0]
  have e1 : RH1E6S10_0026.sL.t = ((39444740618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0026.sL]
  rw [e0, e1] at h
  exact h

theorem band_0027 : RS5.BandZeros ((39444740618 : ℝ) / 65536) ((39449299941 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0027.s0 RH1E6S10_0027.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0027.s0 RH1E6S10_0027.rest = RH1E6S10_0027.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0027.s0 :: RH1E6S10_0027.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0027.s0.t = ((39444740618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0027.s0]
  have e1 : RH1E6S10_0027.sL.t = ((39449299941 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0027.sL]
  rw [e0, e1] at h
  exact h

theorem part_003_1 : RS5.BandZeros ((39440190223 : ℝ) / 65536) ((39449299941 : ℝ) / 65536) 254 := by
  have g0 := band_0026
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0027
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39440190223 : ℝ) / 65536) ((39449299941 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_003_1 <;> assumption
