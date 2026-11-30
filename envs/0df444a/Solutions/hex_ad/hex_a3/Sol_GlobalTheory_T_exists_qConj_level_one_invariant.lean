-- Prove2me | solution 1 for GlobalTheory.T.exists_qConj_level_one_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:10:29.914029+00:00
-- url     : https://prove2.me/submissions/71f8ef49-4119-4a6b-9c18-83f53c8c59ed

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelOne
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelOneStatement
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_FN_exists_conj_level_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℂ ≃+* ℂ) (w N : ℕ) (F : ℍ → ℂ), 0 < N → (∀ γ : SL(2, ℤ), F ∣[(w : ℤ)] γ = F) → (∃ a, HasQ N F a) → ∃ F' : ℍ → ℂ, (∀ γ : SL(2, ℤ), F' ∣[(w : ℤ)] γ = F') ∧ QConj g N F F' := by
  first | exact @GlobalTheory.FN.exists_conj_level_one | exact GlobalTheory.FN.exists_conj_level_one | (intros; apply GlobalTheory.FN.exists_conj_level_one <;> assumption)
end _root_.GlobalTheory.T
