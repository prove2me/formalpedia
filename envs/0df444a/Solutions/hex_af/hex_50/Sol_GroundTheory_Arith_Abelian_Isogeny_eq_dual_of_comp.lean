-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.eq_dual_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:36.739401+00:00
-- url     : https://prove2.me/submissions/63e07a83-1482-4bf7-99ca-34b9b63d01aa

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_ba.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_cancel_right
import Theorems.hex_b6.hex_64.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_comp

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
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
variable (φ : Isogeny E E')
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution {ψ : Isogeny E' E}
    (h : ψ.comp φ = mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')) : ψ = φ.dual :=
  comp_cancel_right φ (h.trans φ.dual_comp.symm)
end GroundTheory.Arith.Abelian.Isogeny
