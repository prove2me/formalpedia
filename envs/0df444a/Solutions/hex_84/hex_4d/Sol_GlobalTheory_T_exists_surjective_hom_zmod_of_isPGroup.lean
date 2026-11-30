-- Prove2me | solution 1 for GlobalTheory.T.exists_surjective_hom_zmod_of_isPGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:29:41.114135+00:00
-- url     : https://prove2.me/submissions/dff33533-2d77-495b-951c-470d7746ad7e

import Mathlib
import Definitions.hex_4d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroup
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroupStatement
import Theorems.hex_ea.hex_73.Thm_GlobalTheory_AlmostEt_exists_surj_hom_zmod_of_isPGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G], IsPGroup p G → ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ := by
  first | exact @GlobalTheory.AlmostEt.exists_surj_hom_zmod_of_isPGroup | exact GlobalTheory.AlmostEt.exists_surj_hom_zmod_of_isPGroup | (intros; apply GlobalTheory.AlmostEt.exists_surj_hom_zmod_of_isPGroup <;> assumption)
end _root_.GlobalTheory.T
