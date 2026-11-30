-- Prove2me | solution 1 for P2M_GroundTheory_Arith_Modular_Weierstrass_chart__toSpec_56f75ca7e356
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:16.660061+00:00
-- url     : https://prove2.me/submissions/cbb03f12-d5ea-46e1-b0d4-007b8afed36a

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
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution (j : Fin 3) :
    Proj.awayι (homGrading W) (var W j) (var_mem W j) one_pos ≫ toSpec W =
      Spec.map (CommRingCat.ofHom (scalarAway W j)) := by
  rw [toSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl
end GroundTheory.Arith.Modular.Weierstrass
