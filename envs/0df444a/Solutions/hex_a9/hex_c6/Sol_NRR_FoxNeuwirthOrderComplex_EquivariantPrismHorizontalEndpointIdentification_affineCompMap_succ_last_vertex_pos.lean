-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.affineCompMap_succ_last_vertex_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:15.560801+00:00
-- url     : https://prove2.me/submissions/a9af610c-f08a-4dc3-b5e4-e6f56812fcd2

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Theorems.hex_2a.hex_51.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_affineCompMap_pos_of_forall_pos
import Theorems.hex_f2.hex_bb.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_succ
import Theorems.hex_a2.hex_67.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_vertex
import Theorems.hex_16.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_mem_prefixSet
import Theorems.hex_60.hex_92.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mem_prefixSet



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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
theorem _root_.solution
    (n N : Nat) (rho : Fin (N + 1) → Equiv.Perm (Fin (n + 1)))
    (j : Fin (n + 1)) :
    0 < affineCompMap n (N + 1) rho
      (stdSimplex.vertex (S := Real) (Fin.last n)) j := by
  rw [affineCompMap_succ]
  apply affineCompMap_pos_of_forall_pos n N (fun i => rho i.castSucc)
  intro i
  change 0 < affineSubdivMap n (rho (Fin.last N))
    (stdSimplex.vertex (S := Real) (Fin.last n)) i
  rw [affineSubdivMap_vertex, prefixBarycenter_apply]
  have hi : i ∈ prefixSet n (rho (Fin.last N)) (Fin.last n) := by
    rw [mem_prefixSet]
    exact Fin.le_last _
  rw [if_pos hi]
  positivity
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
