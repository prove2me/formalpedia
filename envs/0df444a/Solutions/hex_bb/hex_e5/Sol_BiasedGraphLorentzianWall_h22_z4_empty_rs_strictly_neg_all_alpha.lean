-- Prove2me | solution 1 for BiasedGraphLorentzianWall.h22_z4_empty_rs_strictly_neg_all_alpha
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:02:34.541668+00:00
-- url     : https://prove2.me/submissions/b167df07-fa19-4120-8d47-7a82a77058ab

theorem solution (a : Int) (ha : a > 0) :
    -(81 * a * a) < 0 := by
  have ha2 : a * a > 0 := Int.mul_pos ha ha
  have h81 : 81 * a * a = 81 * (a * a) := by grind
  omega
