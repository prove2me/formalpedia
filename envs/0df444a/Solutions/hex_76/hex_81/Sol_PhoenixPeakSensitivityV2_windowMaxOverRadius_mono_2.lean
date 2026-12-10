-- Prove2me | solution 2 for PhoenixPeakSensitivityV2.windowMaxOverRadius_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:49:17.366896+00:00
-- url     : https://prove2.me/submissions/b5a0c35a-8d09-4b11-ad23-1f7fe8f46dcd

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    windowMaxOverRadius p t0 W Δ1 ≤ windowMaxOverRadius p t0 W Δ2 := by
  induction hle with
  | refl => exact Int.le_refl _
  | step _ ih =>
    simp only [windowMaxOverRadius]
    omega
