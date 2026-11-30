-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_excess_event_split_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:02:13.991397+00:00
-- url     : https://prove2.me/submissions/6faf0ee3-f29e-4791-8d2d-c0c1b18ae89c

import Mathlib

theorem solution (m : ℕ) (Rsrm Fsrm Rh Remph Radh : ℝ) (kh : ℕ)
    (hF : Fsrm ≤ Remph + Radh + Real.sqrt (Real.log kh / m)) (ε : ℝ)
    (hgt : Rsrm - Rh - 2 * Radh - Real.sqrt (Real.log kh / m) > ε) :
    Rsrm - Fsrm > ε / 2 ∨ Remph - Rh - Radh > ε / 2 := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  linarith [hc.1, hc.2]
