-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:20.93598+00:00
-- url     : https://prove2.me/submissions/cebff6fd-ce7b-452d-802f-ffc7f294fa1f

import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Theorems.hex_b5.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mem_mixedFaceBadSet_of_incidence


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open RelativeGenericity
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (hfrozen : FrozenPositiveSupportRaySafe hp C
      (assignmentOfMovableParameters hp C base x))
    (havoid : ∀ κ : MixedFaceCase hp C,
      x ∉ mixedFaceBadSet hp C base κ)
    (q : C.Cell) :
    AvoidsPositiveRayCodimTwo hp
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base x) q) := by
  intro w i j hij hdev hmean hzeros
  by_cases hmovable : HasPositiveMovableWitness hp C base x q w i j
  · obtain ⟨κ, hκ⟩ :=
      mem_mixedFaceBadSet_of_incidence hp C base x q w i j hij
        hzeros.1 hzeros.2 hdev hmean hmovable
    exact havoid κ hκ
  · apply hfrozen q w i j hij hdev hmean
    · intro k hk c
      have hki : k ≠ i := by
        intro h
        subst k
        exact (ne_of_gt hk) hzeros.1
      have hkj : k ≠ j := by
        intro h
        subst k
        exact (ne_of_gt hk) hzeros.2
      by_contra hnot
      apply hmovable
      exact ⟨k, hki, hkj, hk, c, hnot⟩
    · exact hzeros
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
