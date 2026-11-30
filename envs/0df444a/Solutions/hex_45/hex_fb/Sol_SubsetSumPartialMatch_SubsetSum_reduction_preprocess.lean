-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.reduction_preprocess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:28:44.758798+00:00
-- url     : https://prove2.me/submissions/3841aadd-d7c4-4e4e-acb0-3ca9b7f413e6

import Mathlib
import Definitions.hex_07.hex_84.Def_SubsetSumPartialMatch_SubsetSum_PRELib_D

open SubsetSumPartialMatch.SubsetSum in
theorem solution (ξ ε : ℚ) (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ P : Program, Deterministic P ∧
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ),
        (Outputs P blankTape (instanceWords z τ) noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨
        (∃ c, IsSolution z τ c ∧ Outputs P blankTape (instanceWords z τ) (solutionWords c)) ∨
        (Outputs P blankTape (instanceWords z τ) (contWords z τ) ∧ N₀ ≤ n ∧
          ManySums (ξ : ℝ) z)) ∧
      ∀ B : ℕ → ℕ, IsSubexpEnvelope B → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n ≥ N, ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
          CostWithin P blankTape (instanceWords z τ)
            (C * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n)) :=
  SubsetSumPartialMatch.SubsetSum.PRE.main_PRE ξ ε hξ hξ4 hε N₀
