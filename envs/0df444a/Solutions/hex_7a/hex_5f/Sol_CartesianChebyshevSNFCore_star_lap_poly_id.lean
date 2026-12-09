-- Prove2me | solution 1 for CartesianChebyshevSNFCore.star_lap_poly_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:35:59.724931+00:00
-- url     : https://prove2.me/submissions/08aedf37-ac7e-4852-8b41-1e1d626e1c6e

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (L m : Int) :
    (L + (m - 1)) * (L + 1) - (m - 1) = L * (L + m) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_comm m L]
  omega
