-- Prove2me | solution 1 for RH1E6S01.part_050_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:04:45.741271+00:00
-- url     : https://prove2.me/submissions/fdff2208-24ea-407f-b0d5-10c8777af619

import Definitions.hex_15.hex_69.Def_RH1E6S01_D050_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0404 : RS5.BandZeros ((11905893930 : ℝ) / 65536) ((11910994876 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0404.s0 RH1E6S01_0404.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0404.s0 RH1E6S01_0404.rest = RH1E6S01_0404.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0404.s0 :: RH1E6S01_0404.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0404.s0.t = ((11905893930 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0404.s0]
  have e1 : RH1E6S01_0404.sL.t = ((11910994876 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0404.sL]
  rw [e0, e1] at h
  exact h

theorem band_0405 : RS5.BandZeros ((11910994876 : ℝ) / 65536) ((11916085587 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0405.s0 RH1E6S01_0405.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0405.s0 RH1E6S01_0405.rest = RH1E6S01_0405.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0405.s0 :: RH1E6S01_0405.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0405.s0.t = ((11910994876 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0405.s0]
  have e1 : RH1E6S01_0405.sL.t = ((11916085587 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0405.sL]
  rw [e0, e1] at h
  exact h

theorem part_050_2 : RS5.BandZeros ((11905893930 : ℝ) / 65536) ((11916085587 : ℝ) / 65536) 254 := by
  have g0 := band_0404
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0405
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11905893930 : ℝ) / 65536) ((11916085587 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_050_2 <;> assumption
