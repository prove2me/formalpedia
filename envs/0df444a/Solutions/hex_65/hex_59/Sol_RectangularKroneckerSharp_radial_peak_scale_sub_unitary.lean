-- Prove2me | solution 1 for RectangularKroneckerSharp.radial_peak_scale_sub_unitary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:00:16.361396+00:00
-- url     : https://prove2.me/submissions/b62b2317-9574-44d2-972a-dad8319f2bf3

theorem solution (m : Int) (hm : m ≥ 6) :
    3 * (m * m) - 4 < m * (m * m) - 3 * (m * m) + 4 := by
  have hsq : m * m ≥ 36 := Int.mul_le_mul hm hm (by omega) (by omega)
  have hcube : m * (m * m) ≥ 6 * (m * m) := Int.mul_le_mul_of_nonneg_right hm (by omega)
  omega
