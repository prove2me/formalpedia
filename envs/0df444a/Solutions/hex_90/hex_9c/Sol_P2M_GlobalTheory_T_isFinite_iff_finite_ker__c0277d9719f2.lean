-- Prove2me | solution 1 for P2M_GlobalTheory_T_isFinite_iff_finite_ker__c0277d9719f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:57.069521+00:00
-- url     : https://prove2.me/submissions/f006e7d7-b2ed-419b-8ea5-e97d99da975a

import Mathlib
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKer
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Theorems.hex_e5.hex_15.Thm_GlobalTheory_AV_AbVar_isFinite_iff_finite_ker
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker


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
theorem _root_.solution : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), IsFinite f.hom.left ↔ Finite (ptMap f).ker := by
  first | exact @GlobalTheory.AV.AbVar.isFinite_iff_finite_ker | exact GlobalTheory.AV.AbVar.isFinite_iff_finite_ker | (intros; apply GlobalTheory.AV.AbVar.isFinite_iff_finite_ker <;> assumption)
end _root_.GlobalTheory.T
