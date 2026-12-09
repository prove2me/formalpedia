-- Prove2me | solution 1 for RH1E6S05.part_048_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:21:54.925181+00:00
-- url     : https://prove2.me/submissions/69c18839-4fd2-47ea-88cb-57309370536a

import Definitions.hex_6b.hex_43.Def_RH1E6S05_D048_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0388 : RS5.BandZeros ((24787727357 : ℝ) / 65536) ((24792488472 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0388.s0 RH1E6S05_0388.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0388.s0 RH1E6S05_0388.rest = RH1E6S05_0388.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0388.s0 :: RH1E6S05_0388.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0388.s0.t = ((24787727357 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0388.s0]
  have e1 : RH1E6S05_0388.sL.t = ((24792488472 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0388.sL]
  rw [e0, e1] at h
  exact h

theorem band_0389 : RS5.BandZeros ((24792488472 : ℝ) / 65536) ((24797240150 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0389.s0 RH1E6S05_0389.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0389.s0 RH1E6S05_0389.rest = RH1E6S05_0389.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0389.s0 :: RH1E6S05_0389.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0389.s0.t = ((24792488472 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0389.s0]
  have e1 : RH1E6S05_0389.sL.t = ((24797240150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0389.sL]
  rw [e0, e1] at h
  exact h

theorem part_048_2 : RS5.BandZeros ((24787727357 : ℝ) / 65536) ((24797240150 : ℝ) / 65536) 254 := by
  have g0 := band_0388
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0389
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24787727357 : ℝ) / 65536) ((24797240150 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_048_2 <;> assumption
