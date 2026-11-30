-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.genericStaircaseIntervalPoint_side_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:27.334979+00:00
-- url     : https://prove2.me/submissions/8d9ea449-29d5-4909-8dca-0f7edcfd1167

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_64.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_genericStaircaseIntervalPoint_eq_map_apply_one
import Theorems.hex_c8.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_genericStaircaseTime_castSucc_comp_sideCoface_of_gt
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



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
    (n : Nat) (r : Fin (n + 2)) (h : Fin (n + 1)) (hrh : h.1 < r.1)
    (x : Delta (n + 1)) :
    genericStaircaseIntervalPoint (n + 1) h.castSucc
        (cofacePoint (n + 1) (Fin.succ r) x) =
      genericStaircaseIntervalPoint n h x := by
  apply Subtype.ext
  calc
    (genericStaircaseIntervalPoint (n + 1) h.castSucc
        (cofacePoint (n + 1) (Fin.succ r) x)).1 =
      stdSimplex.map (S := Real)
        (genericStaircaseTime h.castSucc ∘ (Fin.succ r).succAbove) x
          (1 : Fin 2) := by
            rw [genericStaircaseIntervalPoint_eq_map_apply_one, cofacePoint,
              stdSimplex.map_comp_apply]
    _ = stdSimplex.map (S := Real) (genericStaircaseTime h) x (1 : Fin 2) := by
          rw [genericStaircaseTime_castSucc_comp_sideCoface_of_gt n r h hrh]
    _ = (genericStaircaseIntervalPoint n h x).1 := by
          rw [genericStaircaseIntervalPoint_eq_map_apply_one]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
