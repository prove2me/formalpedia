-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.xAlgEquiv_xC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:44.059894+00:00
-- url     : https://prove2.me/submissions/43e6e486-4d4a-4cce-b907-5931739abde6

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_0e.hex_2a.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassXRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
open Polynomial Polynomial.Bivariate
open GroundTheory.Arith.Modular.Weierstrass
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution : xAlgEquiv W (xC W) = AdjoinRoot.root (xPolynomial W) := by
  change AdjoinRoot.lift _ _ (eval₂_polynomial_XRing W) (AdjoinRoot.mk _ (C X)) = _
  rw [AdjoinRoot.mk_C, AdjoinRoot.lift_of]
  simp
end GroundTheory.Arith.Modular.Weierstrass
