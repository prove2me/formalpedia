-- Prove2me | solution 1 for GlobalTheory.norm_sum_sq_le_fin_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T08:07:24.597106+00:00
-- url     : https://prove2.me/submissions/bce36206-c810-45d6-9bac-3921677ed1f7

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_76.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleLevelOffDiagNormSqLe
import Definitions.hex_6a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirOffDiagonalNormSqLeOfLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {M : Type} [NormedAddCommGroup M] {n : ℕ} (s : Finset (Fin n)) (v : Fin n → M) :
    ‖∑ c ∈ s, v c‖ ^ 2 ≤ (n : ℝ) * ∑ c ∈ s, ‖v c‖ ^ 2 := by
  have h1 : ‖∑ c ∈ s, v c‖ ≤ ∑ c ∈ s, ‖v c‖ := norm_sum_le _ _
  have h2 : (∑ c ∈ s, ‖v c‖) ^ 2 ≤ (s.card : ℝ) * ∑ c ∈ s, ‖v c‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : (s.card : ℝ) ≤ n := by
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : 0 ≤ ∑ c ∈ s, ‖v c‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ c ∈ s, v c‖ ^ 2 ≤ (∑ c ∈ s, ‖v c‖) ^ 2 := by gcongr
    _ ≤ (s.card : ℝ) * ∑ c ∈ s, ‖v c‖ ^ 2 := h2
    _ ≤ (n : ℝ) * ∑ c ∈ s, ‖v c‖ ^ 2 := mul_le_mul_of_nonneg_right h3 h4
end GlobalTheory
