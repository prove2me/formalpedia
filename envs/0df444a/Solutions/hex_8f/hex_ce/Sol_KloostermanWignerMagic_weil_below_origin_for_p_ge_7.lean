-- Prove2me | solution 1 for KloostermanWignerMagic.weil_below_origin_for_p_ge_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:46:55.515358+00:00
-- url     : https://prove2.me/submissions/5ae05992-34cb-4d4e-85b5-4eb98cf523e2

theorem solution (p : Int) (hp : 7 ≤ p) :
    4 * p < (p - 1) * (p - 1) := by
  have hid : (p - 1) * (p - 1) - 4 * p = (p - 7) * (p + 1) + 8 := by grind
  have h1 : 0 ≤ (p - 7) * (p + 1) := Int.mul_nonneg (by omega) (by omega)
  omega
