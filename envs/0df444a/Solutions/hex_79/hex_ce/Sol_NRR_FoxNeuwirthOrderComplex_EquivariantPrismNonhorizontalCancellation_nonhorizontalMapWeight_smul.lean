-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.nonhorizontalMapWeight_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:19.134066+00:00
-- url     : https://prove2.me/submissions/88f4903c-b2be-464b-a065-ee878bc1af20

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_74.hex_92.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_realizedFacetWeight_translateFacetMap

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
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (g : PrimeSymmetry hp)
    (tau : Delta (p - 1) -> Realization p × Set.Icc (0 : Real) 1) :
    nonhorizontalMapWeight hp N L a
        (translateFacetMap hp g tau) =
      nonhorizontalMapWeight hp N L a tau := by
  classical
  unfold nonhorizontalMapWeight
  have hl : MapIsLowerHorizontal (translateFacetMap hp g tau) ↔
      MapIsLowerHorizontal tau := by rfl
  have hu : MapIsUpperHorizontal (translateFacetMap hp g tau) ↔
      MapIsUpperHorizontal tau := by rfl
  by_cases h : ¬ MapIsLowerHorizontal tau ∧ ¬ MapIsUpperHorizontal tau
  · have hg : ¬ MapIsLowerHorizontal (translateFacetMap hp g tau) ∧
        ¬ MapIsUpperHorizontal (translateFacetMap hp g tau) := by
      exact ⟨fun hlow => h.1 (hl.mp hlow), fun hupp => h.2 (hu.mp hupp)⟩
    rw [if_pos hg, if_pos h]
    exact realizedFacetWeight_translateFacetMap hp N L a g tau
  · have hg : ¬ (¬ MapIsLowerHorizontal (translateFacetMap hp g tau) ∧
        ¬ MapIsUpperHorizontal (translateFacetMap hp g tau)) := by
      intro htrans
      exact h ⟨fun hlow => htrans.1 (hl.mpr hlow),
        fun hupp => htrans.2 (hu.mpr hupp)⟩
    rw [if_neg hg, if_neg h]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
