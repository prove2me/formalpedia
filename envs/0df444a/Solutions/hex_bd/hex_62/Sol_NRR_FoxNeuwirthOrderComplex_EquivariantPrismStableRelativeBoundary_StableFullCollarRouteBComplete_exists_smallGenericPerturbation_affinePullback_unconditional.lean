-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.exists_smallGenericPerturbation_affinePullback_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:26.776161+00:00
-- url     : https://prove2.me/submissions/be35bd5a-d2e5-43bc-8877-74aa103ce539

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
import Theorems.hex_0e.hex_8b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_frozenPositiveSupportRaySafe_affinePullback
import Theorems.hex_08.hex_3c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_smallGenericPerturbation


set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open StableFullCollarRouteBGeometry
open StableFullCollarRouteBFacetGeometry
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    Nonempty (SmallGenericPerturbationResult hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells
      (baseData hp F₀ F₁ H A₀ A₁).assignment eps
      (baseData hp F₀ F₁ H A₀ A₁).margin) := by
  let D := baseData hp F₀ F₁ H A₀ A₁
  obtain ⟨B⟩ := safePerturbationBall_affinePullback
    hp F₀ F₁ H A₀ A₁ heps
  exact exists_smallGenericPerturbation hp D.collar.cells D.assignment
    heps D.margin_pos D.coordinateNormMargin
    (frozenPositiveSupportRaySafe_affinePullback hp F₀ F₁ H A₀ A₁) B
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete
