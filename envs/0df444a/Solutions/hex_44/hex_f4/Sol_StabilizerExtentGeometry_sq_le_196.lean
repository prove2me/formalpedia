-- Prove2me | solution 1 for StabilizerExtentGeometry.sq_le_196
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:05:19.431122+00:00
-- url     : https://prove2.me/submissions/4b423852-5084-43e0-afe4-bce206efc60f

import Mathlib.Tactic

theorem solution (z : Int) (hlo : -14 ≤ z) (hhi : z ≤ 14) : z * z ≤ 196 := by
  nlinarith
