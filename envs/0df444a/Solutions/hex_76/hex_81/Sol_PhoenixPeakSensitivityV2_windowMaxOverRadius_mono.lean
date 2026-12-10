-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.windowMaxOverRadius_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:48:10.272548+00:00
-- url     : https://prove2.me/submissions/f0c58bca-9624-4ed5-bebe-9713b1579979

import Mathlib
import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    windowMaxOverRadius p t0 W Δ1 ≤ windowMaxOverRadius p t0 W Δ2 := by
  induction Δ2, hle using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih =>
    exact le_trans ih (by simp only [windowMaxOverRadius]; exact le_max_left _ _)
