-- Prove2me | solution 1 for DistanceKemeny.kmm_exact_kemeny_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:48.044227+00:00
-- url     : https://prove2.me/submissions/6662f18f-4d40-481b-a9c3-fcb5f6e06c56

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (m : Int) :
    3 * (3 * m - 2) + 2 * (2 * m - 2) * (3 * m - 2) - 6 * m * (2 * m - 2) = m + 2 := by
  grind
#print axioms solution
