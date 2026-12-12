-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.radical_axis_concurrence_and_coaxal_power_pencil
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:02:06.779999+00:00
-- url     : https://prove2.me/submissions/d464f512-37a4-4dc0-bfae-6d33f1ee6da3

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry
theorem solution
    (px py c1x c1y r1 c2x c2y r2 c3x c3y r3 w1 w2 : Int) :
    let P1 := (px - c1x) ^ 2 + (py - c1y) ^ 2 - r1 ^ 2;
    let P2 := (px - c2x) ^ 2 + (py - c2y) ^ 2 - r2 ^ 2;
    let P3 := (px - c3x) ^ 2 + (py - c3y) ^ 2 - r3 ^ 2;
    (P1 - P2 = 2 * (c2x - c1x) * px + 2 * (c2y - c1y) * py
               + ((c1x ^ 2 + c1y ^ 2 - r1 ^ 2) - (c2x ^ 2 + c2y ^ 2 - r2 ^ 2))) ∧
    (P1 - P2) + (P2 - P3) = P1 - P3 ∧
    (P1 = P2 → P2 = P3 → P1 = P3) ∧
    w1 * P1 + w2 * P2 = (w1 + w2) * P1 + w2 * (P2 - P1) ∧
    (P1 = P2 → w1 + w2 = 1 → w1 * P1 + w2 * P2 = P1) := by
  intro P1 P2 P3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [P1, P2]; grind
  · grind
  · intro h1 h2; rw [h1, h2]
  · grind
  · intro h hw
    rw [← h]
    have : w1 * P1 + w2 * P1 = (w1 + w2) * P1 := by grind
    rw [this, hw]; grind
