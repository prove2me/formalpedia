-- Prove2me | solution 1 for GlobalTheory.T.surjective_of_isFinite_of_dim_eq_abelianVarietyHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:31:02.683991+00:00
-- url     : https://prove2.me/submissions/2630b575-0106-4124-8aa9-6dac7c8b42ad

import Mathlib
import Definitions.hex_8e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHomStatement
import Theorems.hex_cb.hex_4b.Thm_GlobalTheory_AV_AbVar_surjective_of_isFinite_of_dim_eq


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
theorem _root_.solution : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), A.dim = B.dim → IsFinite f.hom.left → Surjective f.hom.left := by
  first | exact @GlobalTheory.AV.AbVar.surjective_of_isFinite_of_dim_eq | exact GlobalTheory.AV.AbVar.surjective_of_isFinite_of_dim_eq | (intros; apply GlobalTheory.AV.AbVar.surjective_of_isFinite_of_dim_eq <;> assumption)
end _root_.GlobalTheory.T
