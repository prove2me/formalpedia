-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.infToOverlap_xI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:50.169194+00:00
-- url     : https://prove2.me/submissions/c2c38a60-94d9-4236-9deb-7af5c0563b84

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
theorem _root_.solution : infToOverlap W (xI W) = algebraMap _ (Overlap W) (xC W) * yInv W :=
  AdjoinRoot.lift_root (eval₂_infPolynomial W)
end GroundTheory.Arith.Modular.Weierstrass
