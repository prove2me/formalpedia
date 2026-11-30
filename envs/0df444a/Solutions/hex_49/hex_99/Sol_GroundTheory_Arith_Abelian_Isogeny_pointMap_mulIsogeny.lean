-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.pointMap_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:10.772305+00:00
-- url     : https://prove2.me/submissions/55d6e792-6731-4c99-b34b-3f2c3f509797

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Theorems.hex_91.hex_da.Thm_GroundTheory_Arith_Abelian_Isogeny_mulIsogeny_val
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint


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
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) (R : E.toAffine.Point) :
    (mulIsogeny E n hn).pointMap R = n • R := by
  apply pointMap_eq_of_map_translate
  rw [mulIsogeny_val, map_zsmul, map_translate_genericPoint, zsmul_add, map_zsmul]
  rfl
end GroundTheory.Arith.Abelian.Isogeny
