-- Prove2me | solution 1 for BesselRatioRiccatiV3.lt_of_sq_lt_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:30:49.074858+00:00
-- url     : https://prove2.me/submissions/907e5227-1f42-43a3-b982-27e7ea63ee40

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) (h : a * a < b * b) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have : 0 ≤ (a - b) * (a + b) := Int.mul_nonneg (by omega) (by omega)
    grind
