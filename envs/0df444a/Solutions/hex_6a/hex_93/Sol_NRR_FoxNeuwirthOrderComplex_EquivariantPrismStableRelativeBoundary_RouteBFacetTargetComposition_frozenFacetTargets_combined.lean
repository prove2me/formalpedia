-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition.frozenFacetTargets_combined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:35.599795+00:00
-- url     : https://prove2.me/submissions/618fbf16-b79e-4ac3-9581-9acb1491d2ca

import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition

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
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ReferenceAffineOrbitCount
open ExplicitAffineRelativeCollar.RouteB
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentReverse
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericityNonzero
open RouteBEndpointFacetTargets
open ExplicitAffineRelativeCollar.RouteB
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition
theorem _root_.solution
    {Nmid M₀ L₀ M₁ L₁ : Nat}
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
    (a : Assignment hp C) (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (hC : LowerFacetTargets hp C a)
    (hD : UpperFacetTargets hp D b) :
    FrozenFacetTargets hp (combinedCells C D)
      (combinedAssignment C D a b hseam) := by
  intro q k
  cases q with
  | inl q =>
      obtain ⟨target, hfixed, hdet⟩ := hC q k
      refine ⟨target, ?_, hdet⟩
      intro i j hfrozen
      have hh := (isFrozenParameter_localParameter_iff hp
        (combinedCells C D) (Sum.inl q) i j).1 hfrozen
      rcases hh with hlower | hupper
      · have hi0 : (C.vertex q i).time.1 = 0 := by
          change (C.vertex q i).time.1 / 2 = 0 at hlower
          linarith
        change target i j =
          a (RelativeGenericity.localParameter hp C q i j)
        exact hfixed i j hi0
      · have hle := (C.vertex q i).time.2.2
        change (C.vertex q i).time.1 / 2 = 1 at hupper
        exfalso
        linarith
  | inr q =>
      obtain ⟨target, hfixed, hdet⟩ := hD q k
      refine ⟨target, ?_, hdet⟩
      intro i j hfrozen
      have hh := (isFrozenParameter_localParameter_iff hp
        (combinedCells C D) (Sum.inr q) i j).1 hfrozen
      rcases hh with hlower | hupper
      · have hge := (D.vertex q i).time.2.1
        change (1 + (D.vertex q i).time.1) / 2 = 0 at hlower
        exfalso
        linarith
      · have hi1 : (D.vertex q i).time.1 = 1 := by
          change (1 + (D.vertex q i).time.1) / 2 = 1 at hupper
          linarith
        change target i j =
          b (RelativeGenericity.localParameter hp D q i j)
        exact hfixed i j hi1
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition
