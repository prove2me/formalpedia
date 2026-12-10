-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.clock_calendar_aliasing_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:48:21.513232+00:00
-- url     : https://prove2.me/submissions/658d5f23-7cae-4160-a787-95b4865a9534

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Int → Int) (W : Nat) (peak1 tau1 peak2 tau2 : Int)
    (halias : peak1 + tau1 = peak2 + tau2) :
    coincidentWindowSumInt p W peak1 tau1 = coincidentWindowSumInt p W peak2 tau2 ∧
    coincidentWindowSumInt p W (peak1 + (peak2 - peak1)) (tau1 - (peak2 - peak1)) =
      coincidentWindowSumInt p W peak1 tau1 := by
  constructor
  · simp only [coincidentWindowSumInt, halias]
  · simp only [coincidentWindowSumInt]
    have hcancel : peak1 + (peak2 - peak1) + (tau1 - (peak2 - peak1)) = peak1 + tau1 := by omega
    rw [hcancel]
