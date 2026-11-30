-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.measurableSet_mixedFaceBadSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:00.084694+00:00
-- url     : https://prove2.me/submissions/87ac8d96-78cc-4820-ae41-a3cd25707875

import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_3c.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
import Theorems.hex_94.hex_da.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_isClosed_mixedFaceThresholdBadSet
import Theorems.hex_09.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mixedFaceBadSet_eq_iUnion_threshold

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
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
    (base : Assignment hp C) (κ : MixedFaceCase hp C) :
    MeasurableSet (mixedFaceBadSet hp C base κ) := by
  rw [mixedFaceBadSet_eq_iUnion_threshold hp C base κ]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
    (isClosed_mixedFaceThresholdBadSet hp C base κ n m).measurableSet
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
