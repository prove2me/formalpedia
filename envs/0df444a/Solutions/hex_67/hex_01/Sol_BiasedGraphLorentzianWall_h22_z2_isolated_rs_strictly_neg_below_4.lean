-- Prove2me | solution 1 for BiasedGraphLorentzianWall.h22_z2_isolated_rs_strictly_neg_below_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:01:54.647551+00:00
-- url     : https://prove2.me/submissions/90750fd5-1ba2-4ca9-bfa3-27d899679220

theorem solution
    (a d : Int) (ha : a > 0) (hd : d > 0) (hlt : a < 4 * d) :
    4 * a * a * (a - 4 * d) < 0 := by
  have _ := hd
  have h1 : a * a > 0 := Int.mul_pos ha ha
  have h4a : 4 * a * a = 4 * (a * a) := by grind
  have ha2 : 4 * a * a > 0 := by omega
  have hneg : 4 * d - a > 0 := by omega
  have hpos : 4 * a * a * (4 * d - a) > 0 := Int.mul_pos ha2 hneg
  have heq : 4 * a * a * (a - 4 * d) = -(4 * a * a * (4 * d - a)) := by grind
  omega
