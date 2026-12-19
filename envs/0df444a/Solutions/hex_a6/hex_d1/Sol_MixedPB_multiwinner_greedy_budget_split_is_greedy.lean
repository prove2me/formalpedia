-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_budget_split_is_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:18.184486+00:00
-- url     : https://prove2.me/submissions/823952a9-b9ac-417e-af2c-a5cdc699f18f

import Theorems.hex_0d.hex_57.Thm_MixedPB_multiwinner_greedy_variants_equivalent
import Theorems.hex_ff.hex_42.Thm_MixedPB_mixing_early_stopping_greedy_with_greedy_is_greedy

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂)
    (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .standard B₁ P₀ T ∧
        IsGreedyOutcome I .standard B₂ T Pstar := by
  rw [mixing_early_stopping_greedy_with_greedy_is_greedy I B₁ B₂ hB P₀ Pstar]
  constructor
  · rintro ⟨T, h1, h2⟩
    exact ⟨T, (multiwinner_greedy_variants_equivalent I hI B₁ P₀ T).2 h1, h2⟩
  · rintro ⟨T, h1, h2⟩
    exact ⟨T, (multiwinner_greedy_variants_equivalent I hI B₁ P₀ T).1 h1, h2⟩
