-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_common_endpoint_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:27:01.7876+00:00
-- url     : https://prove2.me/submissions/c4e54bb0-0f2d-445b-a2db-ebab721cf3fe

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Theorems.hex_4f.hex_dc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_oscillation_further_refinement
import Theorems.hex_02.hex_bf.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_exists_common_refinement_oscillation


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericPerturbation
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGlobalCancellation
open EquivariantPrismSubdivisionMargin
open EquivariantPrismHorizontalEndpointIdentification
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
set_option maxHeartbeats 0
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp) {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat,
      (∀ (q : TopCell hp N) (u v : StandardSimplex (p - 1)),
        dist (F₀.map (chart hp N q (StandardSimplex.toDelta u)))
          (F₀.map (chart hp N q (StandardSimplex.toDelta v))) < eps) ∧
      (∀ (q : TopCell hp N) (u v : StandardSimplex (p - 1)),
        dist (F₁.map (chart hp N q (StandardSimplex.toDelta u)))
          (F₁.map (chart hp N q (StandardSimplex.toDelta v))) < eps) := by
  obtain ⟨N₀, h₀⟩ := exists_common_refinement_oscillation hp F₀.map heps
  obtain ⟨N₁, h₁⟩ := exists_common_refinement_oscillation hp F₁.map heps
  refine ⟨N₀ + N₁,
    oscillation_further_refinement hp F₀.map N₀ N₁ h₀, ?_⟩
  rw [Nat.add_comm N₀ N₁]
  exact oscillation_further_refinement hp F₁.map N₁ N₀ h₁
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
