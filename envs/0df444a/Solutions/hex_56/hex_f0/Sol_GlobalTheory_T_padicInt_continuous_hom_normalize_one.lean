-- Prove2me | solution 1 for GlobalTheory.T.padicInt_continuous_hom_normalize_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:39:09.694222+00:00
-- url     : https://prove2.me/submissions/30c830c6-77bf-4e0b-ae5b-515a8c040a51

import Mathlib
import Definitions.hex_1e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntContinuousHomNormalizeOne
import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntContinuousHomNormalizeOneStatement
import Theorems.hex_74.hex_93.Thm_GlobalTheory_padicInt_hom_normalize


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
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] (χ : G → ℤ_[p]), Continuous χ → (∀ g h, χ (g * h) = χ g + χ h) → ∀ (g₀ : G), χ g₀ ≠ 0 → ∃ ψ : G → ℤ_[p], Continuous ψ ∧ (∀ g h, ψ (g * h) = ψ g + ψ h) ∧ (∀ g, χ g = 0 → ψ g = 0) ∧ ∃ g, ψ g = 1 := by
  first | exact @GlobalTheory.padicInt_hom_normalize | exact GlobalTheory.padicInt_hom_normalize | (intros; apply GlobalTheory.padicInt_hom_normalize <;> assumption)
end _root_.GlobalTheory.T
