-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.genericStaircaseSpatialPoint_side_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:58.169122+00:00
-- url     : https://prove2.me/submissions/f7c1b823-f5c0-4c7d-a6d5-7f59dea3660d

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_8e.hex_66.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_genericStaircaseSpatialPoint_eq_map
import Theorems.hex_57.hex_c6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_genericStaircaseSpatial_succ_comp_sideCoface_of_le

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
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
theorem _root_.solution
    (n : Nat) (r : Fin (n + 2)) (h : Fin (n + 1)) (hrh : r.1 ≤ h.1)
    (x : Delta (n + 1)) :
    genericStaircaseSpatialPoint (n + 1) (Fin.succ h)
        (cofacePoint (n + 1) r.castSucc x) =
      cofacePoint n r (genericStaircaseSpatialPoint n h x) := by
  calc
    genericStaircaseSpatialPoint (n + 1) (Fin.succ h)
        (cofacePoint (n + 1) r.castSucc x) =
      stdSimplex.map (S := Real)
        (genericStaircaseSpatial (Fin.succ h) ∘ r.castSucc.succAbove) x := by
          rw [genericStaircaseSpatialPoint_eq_map, cofacePoint,
            stdSimplex.map_comp_apply]
    _ = stdSimplex.map (S := Real)
        (r.succAbove ∘ genericStaircaseSpatial h) x := by
          rw [genericStaircaseSpatial_succ_comp_sideCoface_of_le n r h hrh]
    _ = cofacePoint n r (genericStaircaseSpatialPoint n h x) := by
          rw [genericStaircaseSpatialPoint_eq_map, cofacePoint,
            stdSimplex.map_comp_apply]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
