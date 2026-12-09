-- Prove2me | solution 1 for RH1E6S04.part_057_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:32:52.046186+00:00
-- url     : https://prove2.me/submissions/64081e52-211f-4493-a90e-8e3970b64886

import Definitions.hex_5f.hex_fc.Def_RH1E6S04_D057_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0456 : RS5.BandZeros ((21863179960 : ℝ) / 65536) ((21867977084 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0456.s0 RH1E6S04_0456.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0456.s0 RH1E6S04_0456.rest = RH1E6S04_0456.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0456.s0 :: RH1E6S04_0456.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0456.s0.t = ((21863179960 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0456.s0]
  have e1 : RH1E6S04_0456.sL.t = ((21867977084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0456.sL]
  rw [e0, e1] at h
  exact h

theorem band_0457 : RS5.BandZeros ((21867977084 : ℝ) / 65536) ((21872793035 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0457.s0 RH1E6S04_0457.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0457.s0 RH1E6S04_0457.rest = RH1E6S04_0457.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0457.s0 :: RH1E6S04_0457.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0457.s0.t = ((21867977084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0457.s0]
  have e1 : RH1E6S04_0457.sL.t = ((21872793035 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0457.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_0 : RS5.BandZeros ((21863179960 : ℝ) / 65536) ((21872793035 : ℝ) / 65536) 254 := by
  have g0 := band_0456
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0457
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21863179960 : ℝ) / 65536) ((21872793035 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_057_0 <;> assumption
