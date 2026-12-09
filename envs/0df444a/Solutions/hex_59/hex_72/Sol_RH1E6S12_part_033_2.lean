-- Prove2me | solution 1 for RH1E6S12.part_033_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:03:28.341055+00:00
-- url     : https://prove2.me/submissions/395ecedb-5b52-4201-bd71-41b2320813b8

import Definitions.hex_44.hex_be.Def_RH1E6S12_D033_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0268 : RS5.BandZeros ((47079884207 : ℝ) / 65536) ((47084374316 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0268.s0 RH1E6S12_0268.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0268.s0 RH1E6S12_0268.rest = RH1E6S12_0268.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0268.s0 :: RH1E6S12_0268.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0268.s0.t = ((47079884207 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0268.s0]
  have e1 : RH1E6S12_0268.sL.t = ((47084374316 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0268.sL]
  rw [e0, e1] at h
  exact h

theorem band_0269 : RS5.BandZeros ((47084374316 : ℝ) / 65536) ((47088872756 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0269.s0 RH1E6S12_0269.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0269.s0 RH1E6S12_0269.rest = RH1E6S12_0269.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0269.s0 :: RH1E6S12_0269.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0269.s0.t = ((47084374316 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0269.s0]
  have e1 : RH1E6S12_0269.sL.t = ((47088872756 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0269.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_2 : RS5.BandZeros ((47079884207 : ℝ) / 65536) ((47088872756 : ℝ) / 65536) 254 := by
  have g0 := band_0268
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0269
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47079884207 : ℝ) / 65536) ((47088872756 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_033_2 <;> assumption
