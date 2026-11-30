-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB.exists_smallGenericPerturbation_affinePullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:39.309639+00:00
-- url     : https://prove2.me/submissions/2542458d-682b-4a60-83bf-946a9b20fced

import Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
import Definitions.hex_e1.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBStepsOneToSix
import Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
import Theorems.hex_77.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_safePerturbationBall
import Theorems.hex_08.hex_3c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_smallGenericPerturbation


set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    (G : GeometricInput hp F₀ F₁ H A₀ A₁)
    {eps : Real} (heps : 0 < eps) :
    Nonempty (SmallGenericPerturbationResult hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells
      (baseData hp F₀ F₁ H A₀ A₁).assignment eps
      (baseData hp F₀ F₁ H A₀ A₁).margin) := by
  let D := baseData hp F₀ F₁ H A₀ A₁
  obtain ⟨B⟩ := exists_safePerturbationBall hp D.collar.cells D.assignment
    heps D.margin_pos G.facetPolynomialsNonzero
  exact exists_smallGenericPerturbation hp D.collar.cells D.assignment
    heps D.margin_pos D.coordinateNormMargin G.frozenSupportSafe B
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
