-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.dual_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:11:36.621275+00:00
-- url     : https://prove2.me/submissions/652ceca9-a6eb-49c3-abd4-2ab3a43fbea8

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_e0.hex_47.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_val
import Theorems.hex_7e.hex_f5.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_val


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
theorem _root_.solution : φ.dual.comp φ =
    mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') := by
  refine Subtype.ext ?_
  rw [comp_val, dual_val, dualPt, Point.map_map]
  have : φ.comap.comp φ.dualComap =
      (mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap :=
    AlgHom.ext φ.comap_dualComap
  rw [this, map_comap_genericPoint]
end GroundTheory.Arith.Abelian.Isogeny
