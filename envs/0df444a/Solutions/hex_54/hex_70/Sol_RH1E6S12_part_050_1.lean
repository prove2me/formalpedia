-- Prove2me | solution 1 for RH1E6S12.part_050_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:53:23.955387+00:00
-- url     : https://prove2.me/submissions/be1f2492-b1a4-40fd-9137-1e32dcd14c75

import Definitions.hex_bc.hex_f3.Def_RH1E6S12_D050_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0402 : RS5.BandZeros ((47681233823 : ℝ) / 65536) ((47685729209 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0402.s0 RH1E6S12_0402.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0402.s0 RH1E6S12_0402.rest = RH1E6S12_0402.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0402.s0 :: RH1E6S12_0402.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0402.s0.t = ((47681233823 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0402.s0]
  have e1 : RH1E6S12_0402.sL.t = ((47685729209 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0402.sL]
  rw [e0, e1] at h
  exact h

theorem band_0403 : RS5.BandZeros ((47685729209 : ℝ) / 65536) ((47690204419 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0403.s0 RH1E6S12_0403.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0403.s0 RH1E6S12_0403.rest = RH1E6S12_0403.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0403.s0 :: RH1E6S12_0403.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0403.s0.t = ((47685729209 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0403.s0]
  have e1 : RH1E6S12_0403.sL.t = ((47690204419 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0403.sL]
  rw [e0, e1] at h
  exact h

theorem part_050_1 : RS5.BandZeros ((47681233823 : ℝ) / 65536) ((47690204419 : ℝ) / 65536) 254 := by
  have g0 := band_0402
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0403
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47681233823 : ℝ) / 65536) ((47690204419 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_050_1 <;> assumption
