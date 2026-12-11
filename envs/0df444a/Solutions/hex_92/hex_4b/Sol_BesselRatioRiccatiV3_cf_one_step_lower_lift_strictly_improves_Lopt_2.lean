-- Prove2me | solution 2 for BesselRatioRiccatiV3.cf_one_step_lower_lift_strictly_improves_Lopt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:32:50.653249+00:00
-- url     : https://prove2.me/submissions/b218ab9b-556c-4487-88df-195eef16277d

import Mathlib

theorem solution
    (n q xN s0 s1 : Int) (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (hs0 : 0 < s0) (hs1 : 0 < s1)
    (hq0 : s0 * s0 = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN)
    (hq1 : s1 * s1 = (2 * n + 3 * q) * (2 * n + 5 * q) + xN * xN) :
    let a1 := 2 * n + 3 * q
    (s0 < s1) ∧
    (4 * (n + q) * (a1 + s1) + xN * xN < ((2 * n + q) + s0) * (a1 + s1)) := by
  intro a1
  have h01 : s0 < s1 := by nlinarith
  have hga : 2 * n + 3 * q < s0 := by nlinarith
  refine ⟨h01, ?_⟩
  show 4 * (n + q) * ((2 * n + 3 * q) + s1) + xN * xN < ((2 * n + q) + s0) * ((2 * n + 3 * q) + s1)
  have : xN * xN = (s0 - (2*n+3*q)) * (s0 + (2*n+3*q)) := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hga) (sub_pos.2 h01)]
