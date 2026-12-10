-- Prove2me | solution 1 for SchurMultiplierRicci.regular_simplex_exact_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:05:37.019597+00:00
-- url     : https://prove2.me/submissions/c1d02678-f7fe-42ae-ad78-5fd3bf50df71

theorem solution (d : Nat) (hd : 2 ≤ d) :
    (d + 2) * 2 < 3 * (2 * d) ∧
    2 * (d + 2) = 2 * d + 4 := by
  omega
