-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.degree_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:46:33.167839+00:00
-- url     : https://prove2.me/submissions/515433d9-029e-4079-aef5-142b6b6a0c79

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Theorems.hex_c9.hex_3b.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_comp
import Theorems.hex_a8.hex_39.Thm_GroundTheory_Arith_Abelian_map_top_eq_fieldRange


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
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    (ψ.comp φ).degree = ψ.degree * φ.degree := by
  have h1 : (ψ.comp φ).comap.fieldRange = ψ.comap.fieldRange.map φ.comap := by
    rw [comap_comp, ← map_top_eq_fieldRange, ← map_top_eq_fieldRange, ← IntermediateField.map_map]
  have h2 : φ.comap.fieldRange = (⊤ : IntermediateField F E'.toAffine.FunctionField).map φ.comap :=
    (map_top_eq_fieldRange _).symm
  have hle : (ψ.comp φ).comap.fieldRange ≤ φ.comap.fieldRange := by
    rw [h1, h2]; exact IntermediateField.map_mono _ le_top
  have t := relfinrank_mul_relfinrank hle (le_top : φ.comap.fieldRange ≤ ⊤)
  have e : relfinrank (ψ.comp φ).comap.fieldRange φ.comap.fieldRange = ψ.degree := by
    rw [h1, h2, relfinrank_map_map, relfinrank_top_right]; rfl
  have hd : (ψ.comp φ).degree = relfinrank (ψ.comp φ).comap.fieldRange ⊤ := by
    rw [degree, relfinrank_top_right]
  rw [hd, ← t, e, relfinrank_top_right]
  rfl
end GroundTheory.Arith.Abelian.Isogeny
