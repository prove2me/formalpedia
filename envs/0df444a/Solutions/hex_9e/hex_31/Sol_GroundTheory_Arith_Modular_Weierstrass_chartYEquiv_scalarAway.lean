-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.chartYEquiv_scalarAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:06.308879+00:00
-- url     : https://prove2.me/submissions/89f8282b-2d0d-4e9c-8cdc-54f74fdf9e56

import Mathlib
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Definitions.hex_07.hex_72.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassChartIso
import Theorems.hex_7f.hex_77.Thm_GroundTheory_Arith_Modular_Weierstrass_awayEquiv_apply
import Theorems.hex_32.hex_ea.Thm_GroundTheory_Arith_Modular_Weierstrass_awayTo_scalarAway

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
theorem _root_.solution (r : R) : chartYEquiv W (scalarAway W 1 r) = algebraMap R _ r := by
  rw [chartYEquiv, awayEquiv_apply, awayTo_scalarAway]
  simp [dehomY]
end GroundTheory.Arith.Modular.Weierstrass
