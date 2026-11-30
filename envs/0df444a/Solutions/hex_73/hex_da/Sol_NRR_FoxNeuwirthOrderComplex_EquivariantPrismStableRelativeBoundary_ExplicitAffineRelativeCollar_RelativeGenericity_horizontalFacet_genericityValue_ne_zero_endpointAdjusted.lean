-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.horizontalFacet_genericityValue_ne_zero_endpointAdjusted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:33.116684+00:00
-- url     : https://prove2.me/submissions/a3c81a0c-6def-42f8-a416-40a40ff8c34a

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Theorems.hex_23.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_horizontalFacet_genericityValue_ne_zero
import Theorems.hex_59.hex_f4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
theorem _root_.solution
    {F₀ F₁ : EquivariantCoordinateHomotopy.ZeroFreeMap hp}
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀.map)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (D : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (move : MovableParameter hp D.cells → Real)
    (q : D.cells.Cell) (k : Fin (p + 1))
    (hhorizontal : D.cells.IsHorizontalFacet (D.cells.facetClass (q, k))) :
    genericityValue hp D.cells
      (replaceMovable hp D.cells
        (endpointAdjustedAssignment hp D.cells H
          A₀.toRegularApproximation A₁.toRegularApproximation) move)
      (Sum.inl (q, k)) ≠ 0 := by
  apply horizontalFacet_genericityValue_ne_zero hp A₀ A₁ D
  · exact horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment hp H A₀ A₁ D move
  · exact hhorizontal
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
