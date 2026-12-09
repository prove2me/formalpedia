-- Prove2me | solution 1 for DistanceKemeny.kemeny_pointwise_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:09:16.230246+00:00
-- url     : https://prove2.me/submissions/ebf8fabc-b9b1-41d2-80e4-1bf1605d520a

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (d M : Int) :
    M * M - d * (2 * M - d) = (d - M) * (d - M) := by
  first | grind | (constructor <;> grind) | omega
#print axioms solution
