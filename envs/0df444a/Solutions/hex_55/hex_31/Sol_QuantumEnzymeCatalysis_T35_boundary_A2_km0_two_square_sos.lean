-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T35_boundary_A2_km0_two_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:06:05.727233+00:00
-- url     : https://prove2.me/submissions/25fadf91-3ddf-452c-b6d5-9fa5dda29712

import Mathlib

theorem solution (s y : Int) :
    let B := 4 * (s * s) - 2 * s + 1
    let C := 2 * s * (2 * s + 1)
    B * (B * (y * y) - 2 * C * y + 16 * (s * s)) =
    (B * y - C) * (B * y - C) + 12 * ((s * s) * ((2 * s - 1) * (2 * s - 1))) := by
  intro B C
  simp only [B, C]
  ring
