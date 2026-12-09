-- Prove2me | solution 1 for RH1E6S09.part_057_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:50:31.634904+00:00
-- url     : https://prove2.me/submissions/ab55bc72-b4a5-4d32-91dd-7b08620869a3

import Definitions.hex_e7.hex_c6.Def_RH1E6S09_D057_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0460 : RS5.BandZeros ((38153377176 : ℝ) / 65536) ((38157936734 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0460.s0 RH1E6S09_0460.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0460.s0 RH1E6S09_0460.rest = RH1E6S09_0460.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0460.s0 :: RH1E6S09_0460.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0460.s0.t = ((38153377176 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0460.s0]
  have e1 : RH1E6S09_0460.sL.t = ((38157936734 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0460.sL]
  rw [e0, e1] at h
  exact h

theorem band_0461 : RS5.BandZeros ((38157936734 : ℝ) / 65536) ((38162518118 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0461.s0 RH1E6S09_0461.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0461.s0 RH1E6S09_0461.rest = RH1E6S09_0461.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0461.s0 :: RH1E6S09_0461.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0461.s0.t = ((38157936734 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0461.s0]
  have e1 : RH1E6S09_0461.sL.t = ((38162518118 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0461.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_2 : RS5.BandZeros ((38153377176 : ℝ) / 65536) ((38162518118 : ℝ) / 65536) 254 := by
  have g0 := band_0460
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0461
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38153377176 : ℝ) / 65536) ((38162518118 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_057_2 <;> assumption
