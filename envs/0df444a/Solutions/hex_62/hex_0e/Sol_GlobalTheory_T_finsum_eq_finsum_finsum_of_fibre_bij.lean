-- Prove2me | solution 1 for GlobalTheory.T.finsum_eq_finsum_finsum_of_fibre_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:26.599795+00:00
-- url     : https://prove2.me/submissions/22c07dcc-1bd6-4deb-bdf6-2a9080c40263

import Mathlib
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRegroupFibreBij
import Mathlib
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRegroupFibreBijStatement
import Theorems.hex_65.hex_39.Thm_GlobalTheory_finsum_regroup_fibre_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {α ι : Type} {κ : ι → Type} (U : α → ℂ) (W : (i : ι) → κ i → ℂ) (π : α → ι) (Φ : (i : ι) → α → κ i), (Function.support U).Finite → (∀ a, U a ≠ 0 → W (π a) (Φ (π a) a) = U a) → (∀ a a', U a ≠ 0 → U a' ≠ 0 → π a' = π a → Φ (π a) a = Φ (π a) a' → a = a') → (∀ i c, W i c ≠ 0 → ∃ a, π a = i ∧ U a ≠ 0 ∧ Φ i a = c) → ∑ᶠ a, U a = ∑ᶠ i, ∑ᶠ c, W i c := by
  first | (exact @GlobalTheory.finsum_regroup_fibre_bij) | (exact GlobalTheory.finsum_regroup_fibre_bij) | (intros; apply GlobalTheory.finsum_regroup_fibre_bij  <;> assumption)
end _root_.GlobalTheory.T
