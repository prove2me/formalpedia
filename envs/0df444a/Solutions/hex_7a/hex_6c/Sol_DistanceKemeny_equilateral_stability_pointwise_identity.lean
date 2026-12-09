-- Prove2me | solution 1 for DistanceKemeny.equilateral_stability_pointwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:09:14.622259+00:00
-- url     : https://prove2.me/submissions/4c39f60c-6ac4-4e02-9fca-63666d0c87f9

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (a b d M : Int) :
    b * b * (M * M) - 2 * a * b * M * d + a * a * (d * d) = (a * d - b * M) * (a * d - b * M) := by
  first | grind | (constructor <;> grind) | omega
#print axioms solution
