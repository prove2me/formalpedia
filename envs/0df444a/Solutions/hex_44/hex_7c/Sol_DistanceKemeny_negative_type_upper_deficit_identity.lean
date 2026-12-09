-- Prove2me | solution 1 for DistanceKemeny.negative_type_upper_deficit_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:09:13.253944+00:00
-- url     : https://prove2.me/submissions/456ca0bc-5c16-410a-b48c-d633bcc2021b

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (d M : Int) :
    d * (d - M) - 2 * ((d - M) * (d - M)) = (d - M) * (2 * M - d) := by
  first | grind | (constructor <;> grind) | omega
#print axioms solution
