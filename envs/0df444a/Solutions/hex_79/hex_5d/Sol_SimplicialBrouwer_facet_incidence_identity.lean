-- Prove2me | solution 1 for SimplicialBrouwer.facet_incidence_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:41:10.532872+00:00
-- url     : https://prove2.me/submissions/688c4e1a-ee4c-4103-a79e-b6fac35e48c0

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (c : Int) :
    2 + twoChoose2 c - 2 * c = (c - 1) * (c - 2) := by
  unfold twoChoose2
  have hl : c * (c - 1) = c * c - c := by rw [Int.mul_sub, Int.mul_one]
  have hr : (c - 1) * (c - 2) = c * c - 3 * c + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
    have h1 : c * 2 = 2 * c := Int.mul_comm c 2
    rw [h1]
    omega
  rw [hl, hr]
  omega
