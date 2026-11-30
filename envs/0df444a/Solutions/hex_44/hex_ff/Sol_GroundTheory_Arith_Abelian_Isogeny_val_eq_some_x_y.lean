-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.val_eq_some_x_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:16.569972+00:00
-- url     : https://prove2.me/submissions/8ca84d60-e02c-43f7-9d8e-53145a01805d

import Mathlib
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [DecidableEq F] (E E' : WeierstrassCurve F) (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable {E E'} [E.IsElliptic] [E'.IsElliptic]
omit [DecidableEq F] [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Arith.Abelian
namespace Isogeny
theorem _root_.solution (φ : Isogeny E E') : φ.1 = Point.some φ.x φ.y φ.nonsingular := by
  obtain ⟨Q, ⟨x, y, h, rfl, -⟩, -⟩ := φ
  rfl
end Isogeny
end GroundTheory.Arith.Abelian
