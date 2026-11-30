-- Prove2me | solution 1 for GlobalTheory.T.fourTermComplex_restriction_bijective_collapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:24:47.660589+00:00
-- url     : https://prove2.me/submissions/4b101e9c-6e8f-4950-b919-6ef2cdbce992

import Mathlib
import Definitions.hex_dd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapse
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapseStatement
import Theorems.hex_7d.hex_6b.Thm_GlobalTheory_CxCoh_collapse_resMap_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C) (ℓ : D ⥤ C) (q : C ⥤ D) (S : C ⥤ C) (u : 𝟭 C ⟶ S) (w : q ⋙ ℓ ⟶ S) (ε : 𝟭 D ⟶ ℓ ⋙ q), (∀ T, K.QAt (u.app T)) → (∀ U, K.QAt (ℓ.map (ε.app U) ≫ w.app (ℓ.obj U))) → (K.resMap ℓ).Bij := by
  first | exact @GlobalTheory.CxCoh.collapse_resMap_bij | exact GlobalTheory.CxCoh.collapse_resMap_bij | (intros; apply GlobalTheory.CxCoh.collapse_resMap_bij <;> assumption)
end _root_.GlobalTheory.T
