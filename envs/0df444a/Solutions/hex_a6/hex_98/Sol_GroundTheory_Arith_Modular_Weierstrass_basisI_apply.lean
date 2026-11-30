-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.basisI_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:03.659804+00:00
-- url     : https://prove2.me/submissions/9b4d36f5-d50e-4d32-a4cd-86356c4ec65f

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
theorem _root_.solution (i : Fin 3) : basisI W i = xI W ^ (i : ℕ) := by
  rw [basisI, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
end GroundTheory.Arith.Modular.Weierstrass
