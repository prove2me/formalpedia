-- Prove2me | solution 1 for DistanceKemeny.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:09:23.988292+00:00
-- url     : https://prove2.me/submissions/0fb995f6-96e0-4cd5-b856-7e82411ee98b

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
#print axioms solution
