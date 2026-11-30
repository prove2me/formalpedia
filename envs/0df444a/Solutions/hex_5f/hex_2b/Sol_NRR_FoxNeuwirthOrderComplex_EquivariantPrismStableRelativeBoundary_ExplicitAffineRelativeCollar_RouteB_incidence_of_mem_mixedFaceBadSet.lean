-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.incidence_of_mem_mixedFaceBadSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:06.486526+00:00
-- url     : https://prove2.me/submissions/0e633814-74d8-4eb5-9ea8-3aaf43606f2d

import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C)
    (hx : x ∈ mixedFaceBadSet hp C base κ) :
    ∃ w : StandardSimplex p,
      w κ.omitted₀ = 0 ∧
      w κ.omitted₁ = 0 ∧
      (∀ r : Fin (p - 1),
        deviation hp
          (affineValue
            (Polynomials.localVertexMap hp C
              (assignmentOfMovableParameters hp C base x) κ.cell) w) r = 0) ∧
      0 < mean hp
        (affineValue
          (Polynomials.localVertexMap hp C
            (assignmentOfMovableParameters hp C base x) κ.cell) w) := by
  rcases hx with ⟨w, h0, h1, hk, hdev, hmean⟩
  exact ⟨w, h0, h1, hdev, hmean⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
