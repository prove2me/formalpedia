-- Prove2me | solution 1 for RH1E6S17.part_000_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:34:23.102439+00:00
-- url     : https://prove2.me/submissions/a21c875d-0bf8-4ad2-933c-140c297d186f

import Definitions.hex_68.hex_5e.Def_RH1E6S17_D000_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0000 : RS5.BandZeros ((62259200000 : ℝ) / 65536) ((62263589180 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0000.s0 RH1E6S17_0000.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0000.s0 RH1E6S17_0000.rest = RH1E6S17_0000.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0000.s0 :: RH1E6S17_0000.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0000.s0.t = ((62259200000 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0000.s0]
  have e1 : RH1E6S17_0000.sL.t = ((62263589180 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0000.sL]
  rw [e0, e1] at h
  exact h

theorem band_0001 : RS5.BandZeros ((62263589180 : ℝ) / 65536) ((62267965376 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0001.s0 RH1E6S17_0001.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0001.s0 RH1E6S17_0001.rest = RH1E6S17_0001.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0001.s0 :: RH1E6S17_0001.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0001.s0.t = ((62263589180 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0001.s0]
  have e1 : RH1E6S17_0001.sL.t = ((62267965376 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0001.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_0 : RS5.BandZeros ((62259200000 : ℝ) / 65536) ((62267965376 : ℝ) / 65536) 254 := by
  have g0 := band_0000
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0001
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62259200000 : ℝ) / 65536) ((62267965376 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_000_0 <;> assumption
