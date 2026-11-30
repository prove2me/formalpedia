-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.assignment_avoidsOrigin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:46.789735+00:00
-- url     : https://prove2.me/submissions/f2df5dc0-a5e7-4efc-86fa-58542a189d41

import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_bd.hex_0d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackDescent
import Theorems.hex_d7.hex_94.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_affine_pullbackEndpointValue_ne_zero
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismVertexParameters
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepAffinePullbackCompatible hp A)
    (q : (Cells hp A.level).Cell) :
    AvoidsOrigin
      (localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q) := by
  intro w
  change
    (fun c => ∑ i : Fin (p + 1), w i *
      (localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q).value i c) ≠ 0
  convert EndpointStackAffinePullbackCore.affine_pullbackEndpointValue_ne_zero
      hp A q.1 q.2 (StandardSimplex.toDelta w) using 1
  funext c
  apply Finset.sum_congr rfl
  intro x hx
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
