-- Prove2me | solution 1 for RH1E6S13.part_028_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:52:22.285183+00:00
-- url     : https://prove2.me/submissions/c763df2e-a960-4b19-a835-6dd9e9560b5e

import Definitions.hex_21.hex_44.Def_RH1E6S13_D028_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0224 : RS5.BandZeros ((50153202456 : ℝ) / 65536) ((50157685852 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0224.s0 RH1E6S13_0224.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0224.s0 RH1E6S13_0224.rest = RH1E6S13_0224.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0224.s0 :: RH1E6S13_0224.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0224.s0.t = ((50153202456 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0224.s0]
  have e1 : RH1E6S13_0224.sL.t = ((50157685852 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0224.sL]
  rw [e0, e1] at h
  exact h

theorem band_0225 : RS5.BandZeros ((50157685852 : ℝ) / 65536) ((50162134050 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0225.s0 RH1E6S13_0225.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0225.s0 RH1E6S13_0225.rest = RH1E6S13_0225.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0225.s0 :: RH1E6S13_0225.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0225.s0.t = ((50157685852 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0225.s0]
  have e1 : RH1E6S13_0225.sL.t = ((50162134050 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0225.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_0 : RS5.BandZeros ((50153202456 : ℝ) / 65536) ((50162134050 : ℝ) / 65536) 254 := by
  have g0 := band_0224
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0225
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50153202456 : ℝ) / 65536) ((50162134050 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_028_0 <;> assumption
