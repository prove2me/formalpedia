-- Prove2me | solution 1 for BiasedGraphLorentzianWall.h22_bicircular_strict_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:02:51.312178+00:00
-- url     : https://prove2.me/submissions/682211d5-5879-46c1-9b59-6f4bd7108879

theorem solution (a d : Int) (ha : a > 0) (hd : d > 0) (hgt : 198 * a > 467 * d) :
    467 * 3 < 198 * 8 ∧ -(9 * a * a * (198 * a - 467 * d)) < 0 := by
  have _ := hd
  constructor
  · omega
  · have ha2 : a * a > 0 := Int.mul_pos ha ha
    have h9 : 9 * a * a = 9 * (a * a) := by grind
    have hpos : 9 * a * a * (198 * a - 467 * d) > 0 :=
      Int.mul_pos (by omega : 9 * a * a > 0) (by omega : 198 * a - 467 * d > 0)
    omega
