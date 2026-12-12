-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T02_right_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:43:53.946291+00:00
-- url     : https://prove2.me/submissions/b72356c4-3358-417f-8303-ce3d322fab26

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w q x : Nat) (hq : x / (w - 1) + 1 ≤ q) :
    (x / (w - 1) + 1) * (w - 2) - x ≤ intervalDist w q x := by
  have hq2 : (x / (w - 1) + 1) * (w - 2) ≤ q * (w - 2) := Nat.mul_le_mul_right (w - 2) hq
  unfold intervalDist
  cases Nat.decLt x (q * (w - 2)) with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    omega
  | isFalse hge =>
    simp only [hge, ↓reduceIte]
    omega
