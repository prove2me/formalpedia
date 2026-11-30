-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReferenceApproximation_zeroCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:37.797508+00:00
-- url     : https://prove2.me/submissions/264996d8-b365-4d91-82ac-436f6d8d6455

import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_11.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedReferenceApproximation
import Theorems.hex_aa.hex_ba.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_positiveReference_zeroCount_zero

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
    (positiveReferenceApproximation hp).zeroCount =
      (PrimeOrbitCycle.orbitCycle hp).zeroCount
        (ReferenceAffineOrbitCount.referenceIndex hp) :=
  positiveReference_zeroCount_zero hp
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
