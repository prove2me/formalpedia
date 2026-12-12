-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.ford_circle_farey_tangency_and_mediant_descartes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:18:11.991851+00:00
-- url     : https://prove2.me/submissions/b566a622-af3a-4eaf-8280-f3b5ba53cab7

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
import Theorems.hex_a2.hex_db.Thm_ApollonianDescartesCaseyGeometry_sq_eq_zero_int

open ApollonianDescartesCaseyGeometry

theorem solution (p1 q1 p2 q2 : Int) :
    (2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 - (q2 ^ 2 + q1 ^ 2) ^ 2
      = 4 * q1 ^ 2 * q2 ^ 2 * ((p1 * q2 - p2 * q1) ^ 2 - 1) ∧
    (q1 ≠ 0 → q2 ≠ 0 →
      ((2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 = (q2 ^ 2 + q1 ^ 2) ^ 2
        ↔ (p1 * q2 - p2 * q1) ^ 2 = 1)) ∧
    descartesQ2 0 (2 * q1 ^ 2) (2 * q2 ^ 2) (2 * (q1 + q2) ^ 2) = 0 := by
  have hid : (2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 - (q2 ^ 2 + q1 ^ 2) ^ 2
      = 4 * q1 ^ 2 * q2 ^ 2 * ((p1 * q2 - p2 * q1) ^ 2 - 1) := by grind
  refine ⟨hid, ?_, by dsimp only [descartesQ2]; grind⟩
  intro hq1 hq2
  constructor
  · intro heq
    have hz : (4 * q1 ^ 2 * q2 ^ 2) * ((p1 * q2 - p2 * q1) ^ 2 - 1) = 0 := by omega
    have hq1_sq : q1 ^ 2 ≠ 0 := fun h => hq1 (sq_eq_zero_int h)
    have hq2_sq : q2 ^ 2 ≠ 0 := fun h => hq2 (sq_eq_zero_int h)
    have hpref : 4 * q1 ^ 2 * q2 ^ 2 ≠ 0 := by
      have h1 : 4 * q1 ^ 2 ≠ 0 := Int.mul_ne_zero (by omega) hq1_sq
      exact Int.mul_ne_zero h1 hq2_sq
    rcases Int.mul_eq_zero.mp hz with h0 | h1
    · exact absurd h0 hpref
    · omega
  · intro h1
    have : (p1 * q2 - p2 * q1) ^ 2 - 1 = 0 := by omega
    rw [this] at hid; grind
