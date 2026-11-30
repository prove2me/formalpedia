-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.horizontalVertexFixed_replaceMovable_patchedBoundaryAssignment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:40.01427+00:00
-- url     : https://prove2.me/submissions/20af1faf-21f0-4e45-bac4-5d7a2d01aba9

import Definitions.hex_d3.hex_bc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableEndpointBridges
import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Theorems.hex_7a.hex_87.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyBoundary_horizontalVertexFixed_patchedBoundaryAssignment
import Theorems.hex_b3.hex_5b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_replaceMovable_horizontal_localValue


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableCollarRelativeSubdivisionExact
open StableEndpointBridges
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (move : MovableParameter hp C.cells → Real) :
    HorizontalVertexFixed hp A₀ A₁ C
      (replaceMovable hp C.cells
        (patchedBoundaryAssignment hp C.cells F₀ F₁ H A₀ A₁) move) := by
  constructor
  · intro s hs
    rw [replaceMovable_horizontal_localValue hp C.cells
      (patchedBoundaryAssignment hp C.cells F₀ F₁ H A₀ A₁)
      move s (Or.inl hs)]
    exact (horizontalVertexFixed_patchedBoundaryAssignment
      hp F₀ F₁ H A₀ A₁ C).lowerValue s hs
  · intro s hs
    rw [replaceMovable_horizontal_localValue hp C.cells
      (patchedBoundaryAssignment hp C.cells F₀ F₁ H A₀ A₁)
      move s (Or.inr hs)]
    exact (horizontalVertexFixed_patchedBoundaryAssignment
      hp F₀ F₁ H A₀ A₁ C).upperValue s hs
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary
