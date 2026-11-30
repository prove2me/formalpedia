-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.pointMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:23.266663+00:00
-- url     : https://prove2.me/submissions/83a043fe-b8b8-4997-804a-31173ec2cebf

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_57.hex_f1.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_dual
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_comp
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
import Theorems.hex_1f.hex_15.Thm_GroundTheory_Arith_Abelian_exists_zsmul_eq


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
theorem _root_.solution : Function.Surjective φ.pointMap := by
  intro Q
  obtain ⟨P, hP⟩ := exists_zsmul_eq E' (Nat.cast_ne_zero.mpr φ.degree_pos.ne' : (φ.degree : ℤ) ≠ 0) Q
  refine ⟨φ.dual.pointMap P, ?_⟩
  rw [← pointMap_comp, comp_dual, pointMap_mulIsogeny, hP]
end GroundTheory.Arith.Abelian.Isogeny
