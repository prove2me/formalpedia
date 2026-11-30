-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.awayEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:49:13.161492+00:00
-- url     : https://prove2.me/submissions/f8a574ef-7078-4dc7-b8ca-473e3cc62e0d

import Mathlib
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Definitions.hex_07.hex_72.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassChartIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
variable {j : Fin 3} {T : Type u} [CommRing T] (ψ : MvPolynomial (Fin 3) R →+* T)
  (hψ1 : ψ (X j) = 1) (hψF : ψ W.toProjective.polynomial = 0)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution (hsurj : Function.Surjective ψ)
    (θ : T →+* Away (homGrading W) (var W j))
    (hθ : ∀ P, (θ (ψ P)).val = scale (π W) j P) (z : Away (homGrading W) (var W j)) :
    awayEquiv W ψ hψ1 hψF hsurj θ hθ z = awayTo W ψ hψ1 hψF z := rfl
end GroundTheory.Arith.Modular.Weierstrass
