-- Prove2me | solution 1 for BesselRatioRiccatiV3.cf_one_step_lower_lift_strictly_improves_Lopt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:31:56.713594+00:00
-- url     : https://prove2.me/submissions/4f0f3f86-9e7a-44e3-9418-5a935d26d5d5

import Theorems.hex_8b.hex_e9.Thm_BesselRatioRiccatiV3_lt_of_sq_lt_sq

open BesselRatioRiccatiV3

theorem solution
    (n q xN s0 s1 : Int) (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (hs0 : 0 < s0) (hs1 : 0 < s1)
    (hq0 : s0 * s0 = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN)
    (hq1 : s1 * s1 = (2 * n + 3 * q) * (2 * n + 5 * q) + xN * xN) :
    let a1 := 2 * n + 3 * q
    -- Cleared comparison of denominators:
    -- Denom(L^{(1)}) = 2*(2n+2q) + xN^2/(a1 + s1) < (2n+q) + s0 = Denom(L^{opt})
    -- Multiply by (a1 + s1) > 0:
    (s0 < s1) ∧
    (4 * (n + q) * (a1 + s1) + xN * xN < ((2 * n + q) + s0) * (a1 + s1)) := by
  have hs01_sq : s0 * s0 < s1 * s1 := by
    have : 0 < 2 * q * (2 * n + 3 * q) := Int.mul_pos (by omega) (by omega)
    grind
  have hs01 : s0 < s1 := lt_of_sq_lt_sq s0 s1 hs0 hs1 hs01_sq
  refine ⟨hs01, ?_⟩
  -- Difference RHS - LHS = (s0 - (2n+3q))*(a1 + s1) - xN^2 = (s0 - a1)*(a1 + s1) - (s0 - a1)*(s0 + a1)
  --                      = (s0 - a1) * (s1 - s0) > 0!
  have hs0_gt : 2 * n + 3 * q < s0 := by
    have hx2 : 0 < xN * xN := Int.mul_pos hx hx
    exact lt_of_sq_lt_sq (2 * n + 3 * q) s0 (by omega) hs0 (by omega)
  have hpos : 0 < (s0 - (2 * n + 3 * q)) * (s1 - s0) := Int.mul_pos (by omega) (by omega)
  grind
