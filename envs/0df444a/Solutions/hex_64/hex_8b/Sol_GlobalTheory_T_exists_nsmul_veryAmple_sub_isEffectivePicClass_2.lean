-- Prove2me | solution 2 for GlobalTheory.T.exists_nsmul_veryAmple_sub_isEffectivePicClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:51.106485+00:00
-- url     : https://prove2.me/submissions/18597014-5a41-4bf0-aa8c-702fa19fd361

import Mathlib
import Definitions.hex_b8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulVeryAmpleSubIsEffectivePicClass
import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulVeryAmpleSubIsEffectivePicClassStatement
import Theorems.hex_60.hex_30.Thm_GlobalTheory_EffBound_exists_nsmul_sub_eff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) [Nonempty Y] (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H) (M : LB Y) (hH : H.IsLB) (hM : M.IsLB), GlobalTheory.AbLaw.VeryAmpleBy f H s → ∃ c : ℕ, GlobalTheory.EffBound.Eff (c • GlobalTheory.CechPic.cls H hH - GlobalTheory.CechPic.cls M hM) := by
  first | exact @GlobalTheory.EffBound.exists_nsmul_sub_eff | exact GlobalTheory.EffBound.exists_nsmul_sub_eff | (intros; apply GlobalTheory.EffBound.exists_nsmul_sub_eff <;> assumption)
end _root_.GlobalTheory.T
