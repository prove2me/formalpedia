-- Prove2me | solution 3 for GroundTheory.Arith.Modular.Weierstrass.awayEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:00:17.739224+00:00
-- url     : https://prove2.me/submissions/89deae7a-9f18-4c94-ab51-c33cf2cc7262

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
theorem solution (hsurj : Function.Surjective ψ)
    (θ : T →+* Away (homGrading W) (var W j))
    (hθ : ∀ P, (θ (ψ P)).val = scale (π W) j P) (z : Away (homGrading W) (var W j)) :
    awayEquiv W ψ hψ1 hψF hsurj θ hθ z = awayTo W ψ hψ1 hψF z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold awayEquiv; try unfold awayTo; first | rfl | simp_all | ring | omega | grind | aesop)
