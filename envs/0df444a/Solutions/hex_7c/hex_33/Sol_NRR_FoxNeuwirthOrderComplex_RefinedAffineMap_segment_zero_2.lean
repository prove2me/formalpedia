-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment_zero
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-11-30T12:44:33.403053+00:00
-- url     : https://prove2.me/submissions/94100f2d-35af-42bb-a878-777b135ed63f

import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
theorem solution (F G : ContinuousCoordinateMap p) : segment F G 0 = F := by
  ext x i
  simp [NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment]
