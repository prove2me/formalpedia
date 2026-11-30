-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mem_mixedFaceBadSet_of_incidence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:55:34.694422+00:00
-- url     : https://prove2.me/submissions/f8d53de5-0167-4a3c-a11d-916c3a8c07a5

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
    (q : C.Cell) (w : StandardSimplex p)
    (i j : Fin (p + 1)) (hij : i ≠ j)
    (hi : w i = 0) (hj : w j = 0)
    (hdev : ∀ r : Fin (p - 1),
      deviation hp
        (affineValue
          (Polynomials.localVertexMap hp C
            (assignmentOfMovableParameters hp C base x) q) w) r = 0)
    (hmean : 0 < mean hp
      (affineValue
        (Polynomials.localVertexMap hp C
          (assignmentOfMovableParameters hp C base x) q) w))
    (hmovable : HasPositiveMovableWitness hp C base x q w i j) :
    ∃ κ : MixedFaceCase hp C, x ∈ mixedFaceBadSet hp C base κ := by
  rcases hmovable with ⟨k, hki, hkj, hkpos, r, hrmovable⟩
  let κ : MixedFaceCase hp C :=
    { cell := q
      omitted₀ := i
      omitted₁ := j
      omitted_ne := hij
      retained := k
      retained_ne₀ := hki
      retained_ne₁ := hkj
      coordinate := r
      movable := hrmovable }
  refine ⟨κ, ?_⟩
  exact ⟨w, hi, hj, hkpos, hdev, hmean⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
