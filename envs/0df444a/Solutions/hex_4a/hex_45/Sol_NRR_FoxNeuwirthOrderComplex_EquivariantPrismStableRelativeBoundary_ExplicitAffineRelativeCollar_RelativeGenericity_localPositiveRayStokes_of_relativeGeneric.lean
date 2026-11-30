-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.localPositiveRayStokes_of_relativeGeneric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:55.219095+00:00
-- url     : https://prove2.me/submissions/d60aa8d7-9ccc-45c1-9fd0-975550e7d385

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Theorems.hex_e2.hex_5c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_positiveRayGeneralPosition_of_relativeGeneric
import Theorems.hex_17.hex_26.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_FoxNeuwirthRelativeAffineCollar_localPositiveRayStokes_of_positiveRayGeneralPosition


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
    (D : FoxNeuwirthRelativeAffineCollar hp N₀ N₁ M L)
    (base : Assignment hp D.cells) (move : MovableParameter hp D.cells → Real)
    (hgeneric : IsRelativeGeneric hp D.cells base move)
    (hhorizontal : HorizontalPositiveRayCodimTwoSafe hp D.cells
      (replaceMovable hp D.cells base move))
    (havoid : ∀ q : D.cells.Cell,
      AvoidsOrigin
        (localVertexMap hp D.cells (replaceMovable hp D.cells base move) q)) :
    D.LocalPositiveRayStokes hp (replaceMovable hp D.cells base move) := by
  apply D.localPositiveRayStokes_of_positiveRayGeneralPosition hp
  intro q
  exact positiveRayGeneralPosition_of_relativeGeneric hp D.cells base move
    hgeneric hhorizontal havoid q
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
