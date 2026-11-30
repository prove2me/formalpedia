-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.infToOverlap_zI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:51.760737+00:00
-- url     : https://prove2.me/submissions/dab0280a-6377-4cf6-8446-683838195738

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts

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
theorem _root_.solution : infToOverlap W (zI W) = yInv W := by
  change AdjoinRoot.lift _ _ (eval₂_infPolynomial W) (AdjoinRoot.of _ X) = _
  rw [AdjoinRoot.lift_of]
  simp
end GroundTheory.Arith.Modular.Weierstrass
