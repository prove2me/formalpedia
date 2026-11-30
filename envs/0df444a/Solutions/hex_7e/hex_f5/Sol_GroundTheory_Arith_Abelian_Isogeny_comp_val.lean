-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.comp_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:24:41.781934+00:00
-- url     : https://prove2.me/submissions/fc651063-4d99-447f-9327-9f4947e2cac8

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Theorems.hex_d8.hex_e4.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_eq_genEval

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
    (ψ.comp φ).1 = Point.map φ.comap ψ.1 := by
  rw [comap_eq_genEval]; rfl
end GroundTheory.Arith.Abelian.Isogeny
