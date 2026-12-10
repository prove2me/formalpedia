-- Prove2me | solution 1 for FiniteFreeOttoVillani.strong_convexity_hwi_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:58:21.885152+00:00
-- url     : https://prove2.me/submissions/b05d2967-10de-4fac-8e64-0e72ccd269c1

theorem solution (kappa dF ip G W : Int)
    (hconv : 2 * dF ≤ 2 * ip - kappa * (W * W))
    (hcs : ip ≤ G * W) :
    2 * dF ≤ 2 * (G * W) - kappa * (W * W) := by
  omega
