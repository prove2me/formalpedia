-- Prove2me | solution 1 for GlobalTheory.T.separating_family_sum_closed_under_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:42:40.445194+00:00
-- url     : https://prove2.me/submissions/53e2ec96-df9a-46a7-bac1-56ff74e8b065

import Mathlib
import Definitions.hex_3c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeparatingFamilySumClosedUnderProd
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeparatingFamilySumClosedUnderProdStatement
import Theorems.hex_4e.hex_54.Thm_GlobalTheory_sepFamily_prod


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
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] (F : Subfield L) (ι : Type) (s : Finset ι) (x y : ι → L), (∀ j ∈ s, x j ∈ F ∧ y j ∈ F ∧ v (x j) ≤ 1 ∧ v (y j) ≤ 1) → ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ F ∧ b i ∈ F ∧ v (a i) ≤ 1 ∧ v (b i) ≤ 1) ∧ ∀ σ : G, ∑ i, a i * σ • b i = ∏ j ∈ s, (x j - σ • y j) := by
  first | exact @GlobalTheory.sepFamily_prod | exact GlobalTheory.sepFamily_prod | (intros; apply GlobalTheory.sepFamily_prod <;> assumption)
end _root_.GlobalTheory.T
