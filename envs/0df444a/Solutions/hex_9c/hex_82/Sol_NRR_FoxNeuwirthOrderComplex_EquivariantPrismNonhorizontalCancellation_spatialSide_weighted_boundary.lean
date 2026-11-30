-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.spatialSide_weighted_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:22.376688+00:00
-- url     : https://prove2.me/submissions/8b355b56-da07-497a-a5b2-fff551378450

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_56.hex_b9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_iterated_weighted_boundary

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
theorem _root_.solution
    (hp : Nat.Prime (n + 1 + 1)) (N L : Nat) (a : Assignment hp N L)
    (eta : Fin L → Equiv.Perm (Fin (n + 1 + 1))) (h : Fin (n + 1))
    (orbit : PrimeOrbitCycle.TopOrbit hp) :
    (∑ spatial : RefinementWord (n + 1 + 1) N,
      iteratedSign (ZMod (n + 1 + 1)) N spatial *
        ∑ r : Fin (n + 1 + 1), SimplicialChain.faceSign r *
          spatialSideWeight hp N L a eta h
            (iteratedFacetMap n N
              (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
              spatial r)) =
      ∑ j : Fin (n + 1 + 1), SimplicialChain.faceSign j *
        ∑ theta : Fin N → Equiv.Perm (Fin (n + 1)),
          iteratedSign (ZMod (n + 1 + 1)) N theta *
            spatialSideWeight hp N L a eta h
              (iteratedBoundaryMap n N
                (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
                j theta) := by
  exact iterated_weighted_boundary
    (R := ZMod (n + 1 + 1)) (X := Realization (n + 1 + 1))
    (n := n) (N := N)
    (sigma := (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap)
    (W := spatialSideWeight hp N L a eta h)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
