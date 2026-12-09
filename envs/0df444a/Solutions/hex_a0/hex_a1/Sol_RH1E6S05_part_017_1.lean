-- Prove2me | solution 1 for RH1E6S05.part_017_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:46:00.399324+00:00
-- url     : https://prove2.me/submissions/afc0c434-f279-4994-b0fc-723a3b404bd8

import Definitions.hex_9d.hex_3c.Def_RH1E6S05_D017_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0138 : RS5.BandZeros ((23597145430 : ℝ) / 65536) ((23601909141 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0138.s0 RH1E6S05_0138.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0138.s0 RH1E6S05_0138.rest = RH1E6S05_0138.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0138.s0 :: RH1E6S05_0138.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0138.s0.t = ((23597145430 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0138.s0]
  have e1 : RH1E6S05_0138.sL.t = ((23601909141 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0138.sL]
  rw [e0, e1] at h
  exact h

theorem band_0139 : RS5.BandZeros ((23601909141 : ℝ) / 65536) ((23606691556 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0139.s0 RH1E6S05_0139.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0139.s0 RH1E6S05_0139.rest = RH1E6S05_0139.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0139.s0 :: RH1E6S05_0139.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0139.s0.t = ((23601909141 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0139.s0]
  have e1 : RH1E6S05_0139.sL.t = ((23606691556 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0139.sL]
  rw [e0, e1] at h
  exact h

theorem part_017_1 : RS5.BandZeros ((23597145430 : ℝ) / 65536) ((23606691556 : ℝ) / 65536) 254 := by
  have g0 := band_0138
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0139
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23597145430 : ℝ) / 65536) ((23606691556 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_017_1 <;> assumption
