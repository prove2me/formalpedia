-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm07_petz_third_derivative_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:37:42.812554+00:00
-- url     : https://prove2.me/submissions/0e8d0265-9291-4702-b310-3f86e6e9f9ff

theorem solution (f2 f3 : Int) :
    -- Cleared by 6: coeff of t^3 in f(1+t) is f3; in (1+t)f((1+t)^{-1}) is -f3 - 3*f2
    (f3 - (-f3 - 3 * f2) = 0) <-> (2 * f3 + 3 * f2 = 0) := by
  omega
