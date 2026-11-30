-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.comap_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:24.333544+00:00
-- url     : https://prove2.me/submissions/1275f4ce-8d28-40ec-8290-4fc68909469f

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
import Theorems.hex_eb.hex_0c.Thm_GroundTheory_Global_ffMap_genY
import Theorems.hex_46.hex_15.Thm_GroundTheory_Global_ffMap_algebraMap
import Theorems.hex_6a.hex_f6.Thm_GroundTheory_Global_ringHom_ext_functionField
import Theorems.hex_c2.hex_36.Thm_GroundTheory_Arith_Abelian_Isogeny_map_x
import Theorems.hex_bd.hex_a8.Thm_GroundTheory_Arith_Abelian_Isogeny_map_y
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_54.hex_06.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') (f : E'.toAffine.FunctionField) :
    (φ.map σ).comap (ffMap σ E' f) = ffMap σ E (φ.comap f) := by
  have e : (φ.map σ).comap.toRingHom.comp (ffMap σ E') = (ffMap σ E).comp φ.comap.toRingHom := by
    apply ringHom_ext_functionField
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ffMap_algebraMap,
        AlgHom.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ffMap_genX,
        Isogeny.comap_genX, Isogeny.map_x]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ffMap_genY,
        Isogeny.comap_genY, Isogeny.map_y]
  exact DFunLike.congr_fun e f
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
