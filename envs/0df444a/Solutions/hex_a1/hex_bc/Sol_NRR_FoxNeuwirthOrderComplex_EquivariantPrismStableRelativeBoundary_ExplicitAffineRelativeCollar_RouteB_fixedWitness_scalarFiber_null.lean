-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.fixedWitness_scalarFiber_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:08.964269+00:00
-- url     : https://prove2.me/submissions/b384e92b-5ab3-4f53-90ec-c21b2c93951f

import Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Theorems.hex_98.hex_ee.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_volume_mixedFaceScalarFiber_eq_zero


set_option autoImplicit true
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
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (w : StandardSimplex p)
    (r : Fin (p - 1))
    (hr : deviationOrbitCoefficient hp C κ w r ≠ 0) :
    MeasureTheory.volume (mixedFaceScalarFiber hp C base x κ w) = 0 :=
  volume_mixedFaceScalarFiber_eq_zero hp C base x κ w r hr
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
