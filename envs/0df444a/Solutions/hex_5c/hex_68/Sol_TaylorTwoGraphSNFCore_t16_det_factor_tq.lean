-- Prove2me | solution 1 for TaylorTwoGraphSNFCore.t16_det_factor_tq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T10:26:35.173851+00:00
-- url     : https://prove2.me/submissions/5b6fe786-a25a-4c83-85c7-0ca742e729d6

theorem solution (q t : Int) (hq : q - 9 = 4 * t) :
    (q - 9) * (q - 9) = 16 * (t * t) := by
  rw [hq]
  calc
    (4 * t) * (4 * t) = 4 * (t * (4 * t)) := Int.mul_assoc 4 t (4 * t)
    _ = 4 * ((4 * t) * t) := by rw [Int.mul_comm t (4 * t)]
    _ = 4 * (4 * (t * t)) := by rw [Int.mul_assoc 4 t t]
    _ = (4 * 4) * (t * t) := (Int.mul_assoc 4 4 (t * t)).symm
    _ = 16 * (t * t) := rfl
