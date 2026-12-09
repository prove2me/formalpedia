-- Prove2me | solution 1 for RH1E6S03.part_056_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:19:27.02056+00:00
-- url     : https://prove2.me/submissions/30bbe3dd-e396-4d43-9e1c-01549796fc2f

import Definitions.hex_86.hex_45.Def_RH1E6S03_D056_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0448 : RS5.BandZeros ((18582678296 : ℝ) / 65536) ((18587557784 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0448.s0 RH1E6S03_0448.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0448.s0 RH1E6S03_0448.rest = RH1E6S03_0448.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0448.s0 :: RH1E6S03_0448.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0448.s0.t = ((18582678296 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0448.s0]
  have e1 : RH1E6S03_0448.sL.t = ((18587557784 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0448.sL]
  rw [e0, e1] at h
  exact h

theorem band_0449 : RS5.BandZeros ((18587557784 : ℝ) / 65536) ((18592437153 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0449.s0 RH1E6S03_0449.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0449.s0 RH1E6S03_0449.rest = RH1E6S03_0449.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0449.s0 :: RH1E6S03_0449.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0449.s0.t = ((18587557784 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0449.s0]
  have e1 : RH1E6S03_0449.sL.t = ((18592437153 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0449.sL]
  rw [e0, e1] at h
  exact h

theorem part_056_0 : RS5.BandZeros ((18582678296 : ℝ) / 65536) ((18592437153 : ℝ) / 65536) 254 := by
  have g0 := band_0448
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0449
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18582678296 : ℝ) / 65536) ((18592437153 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_056_0 <;> assumption
