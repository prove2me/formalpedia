-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.assignment_avoidsOrigin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:03.728732+00:00
-- url     : https://prove2.me/submissions/248ab642-4ace-4c42-8358-7b6695f0c709

import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_56.hex_8d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackGlobalDescent
import Theorems.hex_57.hex_e0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_affine_selectedEndpointValue_ne_zero
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
noncomputable section
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepLastVertexCompatible hp A)
    (q : (Cells hp A.level).Cell) :
    AffinePositiveRayBoundary.VertexMap.AvoidsOrigin
      (Polynomials.localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q) := by
  intro w
  change
    (fun c => ∑ i : Fin (p + 1), w i *
      (Polynomials.localVertexMap hp (Cells hp A.level)
        (assignment hp A hcompat) q).value i c) ≠ 0
  have h := EndpointStackLastVertexCore.affine_selectedEndpointValue_ne_zero hp A q.1 q.2
    (StandardSimplex.toDelta w)
  intro hz
  apply h
  calc
    (fun c => ∑ i : Fin (p + 1), (StandardSimplex.toDelta w) i *
        A.map (vertex hp A.level q.1
          (EndpointStackLastVertexCore.endpointIndex hp q.2 i)) c) =
        (fun c => ∑ i : Fin (p + 1), w i *
          A.map (vertex hp A.level q.1
            (EndpointStackLastVertexCore.endpointIndex hp q.2 i)) c) := by
      funext c
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
    _ = 0 := hz
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
