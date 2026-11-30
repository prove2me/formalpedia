-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.affine_pullbackEndpointValue_eq_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:20.872968+00:00
-- url     : https://prove2.me/submissions/e19fe74c-11aa-4593-a3d9-4224cd9a699e

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
import Theorems.hex_1f.hex_eb.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_affine_pullbackVertexValue_eq_spatial
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d n : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (q : TopCell hp A.level)
    (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 1))
    (w : Delta p) :
    (fun c => ∑ i : Fin (p + 1), w i *
        pullbackVertexValue (p - 1) r
          (fun j => A.map (RefinedAffineMap.vertex hp A.level q
            (parentIndex (p := p) hp j)))
          (cylinderIndex (p := p) hp i) c) =
      RefinedAffineMap.value hp A.level A.map q
        (StandardSimplex.ofDelta (RelativeSubdivisionCylinderCombinatorics.spatialPoint (p - 1) r
          (RelativeSubdivisionOneStepCells.localWeight hp w))) := by
  have h := affine_pullbackVertexValue_eq_spatial
      (d := p - 1) (q := r)
      (V := fun j => A.map (RefinedAffineMap.vertex hp A.level q j))
      (w := RelativeSubdivisionOneStepCells.localWeight hp w)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp.pos)
  convert h using 1
  · funext c
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
  · funext c
    unfold RefinedAffineMap.value RefinedAffineMap.vertexValue
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore
