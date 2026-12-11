-- Prove2me | solution 1 for QuantumEpidemiology.T18_bhatia_mirsky_2x2_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:21:58.584486+00:00
-- url     : https://prove2.me/submissions/590985aa-38ed-44fa-821e-77e854a8119c

import Mathlib.Tactic

theorem solution (c s : Int) :
    4 * (c * c) * (s * s) ≤ (c * c + s * s) * (c * c + s * s) := by
  nlinarith [sq_nonneg (c * c - s * s)]
