-- Prove2me | solution 1 for GlobalTheory.T.mean_fundamentalDomain_eq_one_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:38:18.582544+00:00
-- url     : https://prove2.me/submissions/b257754d-14e1-47de-ad1a-51d2adf42f7f

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanFundamentalDomainOfLe
import Mathlib
import Definitions.hex_fd.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanFundamentalDomainOfLeStatement
import Theorems.hex_37.hex_13.Thm_GlobalTheory_mean_fundamentalDomain_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Λ Λ₁ : AddSubgroup (Fin g → ℂ)) (Fd D₁ : Set (Fin g → ℂ)) (f : (Fin g → ℂ) → ℝ), Countable Λ₁ → Λ ≤ Λ₁ → IsAddFundamentalDomain Λ Fd volume → IsAddFundamentalDomain Λ₁ D₁ volume → volume Fd ≠ ⊤ → (∀ a ∈ Λ₁, ∀ z, f (z + a) = f z) → (∫ z in D₁, f z) / (volume D₁).toReal = 1 → IntegrableOn f Fd volume ∧ (∫ z in Fd, f z) / (volume Fd).toReal = 1 := by
  first | exact @GlobalTheory.mean_fundamentalDomain_of_le | exact GlobalTheory.mean_fundamentalDomain_of_le | (intros; apply GlobalTheory.mean_fundamentalDomain_of_le <;> assumption)
end _root_.GlobalTheory.T
