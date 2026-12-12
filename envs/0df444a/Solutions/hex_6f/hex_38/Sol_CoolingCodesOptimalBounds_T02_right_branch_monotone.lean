-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T02_right_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:42:02.107656+00:00
-- url     : https://prove2.me/submissions/3d97bca5-fee0-451e-983d-18da50bd2826

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w q x : Nat) (hq : x / (w - 1) + 1 ≤ q) :
    (x / (w - 1) + 1) * (w - 2) - x ≤ intervalDist w q x := by
  unfold intervalDist
  have h1 : (x / (w - 1) + 1) * (w - 2) ≤ q * (w - 2) := Nat.mul_le_mul_right _ hq
  have h2 : (x / (w - 1) + 1) * (w - 1) ≤ q * (w - 1) := Nat.mul_le_mul_right _ hq
  have h3 : (x / (w - 1) + 1) * (w - 2) ≤ (x / (w - 1) + 1) * (w - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  split <;> (try split) <;> omega
