-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReferenceApproximation_zeroCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:38.812248+00:00
-- url     : https://prove2.me/submissions/54525e65-26cd-45a0-b893-032efc0fc051

import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_11.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedReferenceApproximation
import Theorems.hex_58.hex_cf.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_negativeReference_zeroCount_zero

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
theorem _root_.solution
    (hp : Nat.Prime p) :
    (negativeReferenceApproximation hp).zeroCount = 0 :=
  negativeReference_zeroCount_zero hp
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
