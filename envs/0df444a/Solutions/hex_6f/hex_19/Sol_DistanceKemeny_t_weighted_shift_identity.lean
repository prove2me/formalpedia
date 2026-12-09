-- Prove2me | solution 1 for DistanceKemeny.t_weighted_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:41.305104+00:00
-- url     : https://prove2.me/submissions/5bebfa1a-c55a-4b2d-a100-05df588725e3

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (c : Int) (xs : List (Int × Int)) :
    sumTShift2 c xs = sumTY2 xs - 2 * c * sumTY xs + (c * c) * sumT xs := by
  induction xs with
  | nil => simp [sumTShift2, sumTY2, sumTY, sumT]
  | cons p rest ih =>
    obtain ⟨t, y⟩ := p
    simp only [sumTShift2, sumTY2, sumTY, sumT]
    rw [ih]; grind
#print axioms solution
