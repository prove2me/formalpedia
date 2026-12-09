-- Prove2me | solution 1 for RH1E6S05.part_006_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:20:55.901459+00:00
-- url     : https://prove2.me/submissions/3c60f2db-c648-49b9-8ceb-5082bdb7def5

import Definitions.hex_18.hex_2c.Def_RH1E6S05_D006_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0054 : RS5.BandZeros ((23195887584 : ℝ) / 65536) ((23200677584 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0054.s0 RH1E6S05_0054.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0054.s0 RH1E6S05_0054.rest = RH1E6S05_0054.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0054.s0 :: RH1E6S05_0054.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0054.s0.t = ((23195887584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0054.s0]
  have e1 : RH1E6S05_0054.sL.t = ((23200677584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0054.sL]
  rw [e0, e1] at h
  exact h

theorem band_0055 : RS5.BandZeros ((23200677584 : ℝ) / 65536) ((23205458084 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0055.s0 RH1E6S05_0055.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0055.s0 RH1E6S05_0055.rest = RH1E6S05_0055.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0055.s0 :: RH1E6S05_0055.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0055.s0.t = ((23200677584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0055.s0]
  have e1 : RH1E6S05_0055.sL.t = ((23205458084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0055.sL]
  rw [e0, e1] at h
  exact h

theorem part_006_3 : RS5.BandZeros ((23195887584 : ℝ) / 65536) ((23205458084 : ℝ) / 65536) 254 := by
  have g0 := band_0054
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0055
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23195887584 : ℝ) / 65536) ((23205458084 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_006_3 <;> assumption
