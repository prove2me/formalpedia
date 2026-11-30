-- Prove2me | solution 1 for GlobalTheory.T.mean_zero_comp_smul_periodic_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:39.587186+00:00
-- url     : https://prove2.me/submissions/81b77e0f-ee96-4d5d-b8df-2a487aa9894a

import Mathlib
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanZeroCompSmulPeriodicFundamentalDomain
import Mathlib
import Definitions.hex_db.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeanFundamentalDomainEqOfPeriodic
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanZeroCompSmulPeriodicFundamentalDomainStatement
import Theorems.hex_67.hex_2a.Thm_GlobalTheory_mean_zero_comp_smul_of_periodic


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
theorem _root_.solution : ∀ (n : Type) [Fintype n] (L : AddSubgroup (n → ℝ)) [Countable L] (D : Set (n → ℝ)) (k : (n → ℝ) → ℂ) (q : ℝ), 0 < q → MeasureTheory.IsAddFundamentalDomain L D MeasureTheory.volume → 0 < MeasureTheory.volume D → MeasureTheory.volume D < ⊤ → Continuous k → (∃ C : ℝ, ∀ s, ‖k s‖ ≤ C) → (∀ p ∈ L, ∀ s, k (s + p) = k s) → ∫ s in D, k s = 0 → ∀ (L₁ : AddSubgroup (n → ℝ)) [Countable L₁] (D₁ : Set (n → ℝ)), MeasureTheory.IsAddFundamentalDomain L₁ D₁ MeasureTheory.volume → MeasureTheory.volume D₁ < ⊤ → (∀ p ∈ L₁, ∀ s, k (q • (s + p)) = k (q • s)) → ∫ s in D₁, k (q • s) = 0 := by
  first | exact @GlobalTheory.mean_zero_comp_smul_of_periodic | exact GlobalTheory.mean_zero_comp_smul_of_periodic | (intros; apply GlobalTheory.mean_zero_comp_smul_of_periodic <;> assumption)
end _root_.GlobalTheory.T
