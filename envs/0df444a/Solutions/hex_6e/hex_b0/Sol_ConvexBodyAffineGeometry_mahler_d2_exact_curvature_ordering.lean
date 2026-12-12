-- Prove2me | solution 1 for ConvexBodyAffineGeometry.mahler_d2_exact_curvature_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:46:45.056826+00:00
-- url     : https://prove2.me/submissions/a9f97785-e464-4514-8699-fcc992560834

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    let c2_scaled := 240000 - 2 * piN ^ 2
    let C2_scaled := 2 * piN ^ 2 - 90000
    0 < c2_scaled ∧ c2_scaled < C2_scaled := by
  intro c2_scaled C2_scaled
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  have hhi2 : piN ^ 2 ≤ 315 ^ 2 := by
    have : 315 ^ 2 - piN ^ 2 = (315 - piN) * (315 + piN) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ 315 - piN) (by omega : 0 ≤ 315 + piN)
    omega
  exact ⟨by omega, by omega⟩
