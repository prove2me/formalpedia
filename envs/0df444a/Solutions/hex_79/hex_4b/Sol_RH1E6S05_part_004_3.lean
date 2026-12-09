-- Prove2me | solution 1 for RH1E6S05.part_004_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:18:12.776144+00:00
-- url     : https://prove2.me/submissions/0988d48e-99d9-46c5-8aa4-c0b160d0326a

import Definitions.hex_85.hex_c1.Def_RH1E6S05_D004_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0038 : RS5.BandZeros ((23119395300 : ℝ) / 65536) ((23124177333 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0038.s0 RH1E6S05_0038.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0038.s0 RH1E6S05_0038.rest = RH1E6S05_0038.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0038.s0 :: RH1E6S05_0038.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0038.s0.t = ((23119395300 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0038.s0]
  have e1 : RH1E6S05_0038.sL.t = ((23124177333 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0038.sL]
  rw [e0, e1] at h
  exact h

theorem band_0039 : RS5.BandZeros ((23124177333 : ℝ) / 65536) ((23128949863 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0039.s0 RH1E6S05_0039.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0039.s0 RH1E6S05_0039.rest = RH1E6S05_0039.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0039.s0 :: RH1E6S05_0039.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0039.s0.t = ((23124177333 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0039.s0]
  have e1 : RH1E6S05_0039.sL.t = ((23128949863 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0039.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_3 : RS5.BandZeros ((23119395300 : ℝ) / 65536) ((23128949863 : ℝ) / 65536) 254 := by
  have g0 := band_0038
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0039
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23119395300 : ℝ) / 65536) ((23128949863 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_004_3 <;> assumption
