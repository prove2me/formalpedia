-- Prove2me | solution 1 for GlobalTheory.T.abelianVarietyAmpleClass_cechPicardClass_iff_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:24.037535+00:00
-- url     : https://prove2.me/submissions/c3f3fe9d-0c37-4230-a884-f52750b95850

import Mathlib
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cf.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmpleStatement
import Theorems.hex_e1.hex_fd.Thm_GlobalTheory_AmpleClsIff_isAmpleCls_cls_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : AbVar K) (L : LB A.X.left) (hL : L.IsLB), IsAmpleCls (cls L hL) ↔ IsAmpleLB L := by
  first | exact @GlobalTheory.AmpleClsIff.isAmpleCls_cls_iff | exact GlobalTheory.AmpleClsIff.isAmpleCls_cls_iff | (intros; apply GlobalTheory.AmpleClsIff.isAmpleCls_cls_iff <;> assumption)
end _root_.GlobalTheory.T
