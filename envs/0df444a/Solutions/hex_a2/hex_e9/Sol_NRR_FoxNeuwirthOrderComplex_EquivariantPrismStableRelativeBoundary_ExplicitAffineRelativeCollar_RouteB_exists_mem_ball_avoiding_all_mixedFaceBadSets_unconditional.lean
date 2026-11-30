-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_mem_ball_avoiding_all_mixedFaceBadSets_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:52.714754+00:00
-- url     : https://prove2.me/submissions/368491ba-a824-4058-86fa-575813a8e436

import Definitions.hex_3c.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Theorems.hex_03.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_mem_ball_avoiding_all_mixedFaceBadSets


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open scoped BigOperators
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
    (base : Assignment hp C)
    (center : MovableParameterSpace hp C) (radius : Real)
    (hball : volume (Metric.ball center radius) ≠ 0) :
    ∃ x ∈ Metric.ball center radius,
      ∀ κ : MixedFaceCase hp C, x ∉ mixedFaceBadSet hp C base κ := by
  apply exists_mem_ball_avoiding_all_mixedFaceBadSets hp C base center radius hball
  exact fun κ => mixedFaceBadSetNullCertificate hp C base κ
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
