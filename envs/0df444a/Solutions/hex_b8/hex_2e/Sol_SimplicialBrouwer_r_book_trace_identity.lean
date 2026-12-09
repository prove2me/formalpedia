-- Prove2me | solution 1 for SimplicialBrouwer.r_book_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:44:08.741146+00:00
-- url     : https://prove2.me/submissions/e300d61a-da13-4192-b652-e3a1aa929f43

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r t : Int) :
    (t + r) + (t - 1) * r = (r + 1) * t := by
  rw [Int.sub_mul, Int.one_mul, Int.add_mul, Int.one_mul, Int.mul_comm t r]
  omega
