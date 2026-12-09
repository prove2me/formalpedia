-- Prove2me | solution 1 for CartesianChebyshevSNFCore.path_lap_boundary_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:34:46.285665+00:00
-- url     : https://prove2.me/submissions/404f7c96-ca58-49ed-a851-91c41c086d4d

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (x u1 u0 : Int) :
    (x + 1) * u1 - u0 = x * u1 + (u1 - u0) := by
  rw [Int.add_mul, Int.one_mul]
  omega
