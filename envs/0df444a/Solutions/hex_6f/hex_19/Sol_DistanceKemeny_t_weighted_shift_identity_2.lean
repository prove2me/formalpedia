-- Prove2me | solution 2 for DistanceKemeny.t_weighted_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:10:43.770558+00:00
-- url     : https://prove2.me/submissions/124365d7-ef7c-4c61-aa4e-2a2a13197d40

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (c : Int) (xs : List (Int × Int)) :
    sumTShift2 c xs = sumTY2 xs - 2 * c * sumTY xs + (c * c) * sumT xs := by
  induction xs with
  | nil =>
    dsimp [sumTShift2, sumTY2, sumTY, sumT]
    omega
  | cons p rest ih =>
    rcases p with ⟨t, y⟩
    dsimp [sumTShift2, sumTY2, sumTY, sumT]
    have hpt : t * ((y - c) * (y - c)) = t * (y * y) - 2 * c * (t * y) + (c * c) * t := by
      have e1 : (y - c) * (y - c) = y * y - 2 * c * y + c * c := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y c, Int.mul_assoc 2 c y]
        omega
      rw [e1, Int.mul_add, Int.mul_sub]
      have e2 : t * (2 * c * y) = 2 * c * (t * y) := by
        rw [← Int.mul_assoc t (2 * c) y, Int.mul_comm t (2 * c), Int.mul_assoc (2 * c) t y]
      have e3 : t * (c * c) = (c * c) * t := Int.mul_comm t (c * c)
      rw [e2, e3]
    rw [ih, hpt, Int.mul_add (2 * c) (t * y) (sumTY rest), Int.mul_add (c * c) t (sumT rest)]
    omega
