-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.basisX_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:49.188157+00:00
-- url     : https://prove2.me/submissions/6311f117-eb5c-44b9-938d-ceea396e02d5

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
variable [Nontrivial R]
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution (i : Fin 3) : basisX W i = AdjoinRoot.root (xPolynomial W) ^ (i : ℕ) := by
  rw [basisX, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
end GroundTheory.Arith.Modular.Weierstrass
