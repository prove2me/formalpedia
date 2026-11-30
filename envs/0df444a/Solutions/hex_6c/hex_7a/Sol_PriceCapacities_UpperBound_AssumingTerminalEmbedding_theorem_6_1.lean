-- Prove2me | solution 1 for PriceCapacities.UpperBound.AssumingTerminalEmbedding.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:47.678801+00:00
-- url     : https://prove2.me/submissions/9bd75260-1f92-4808-9fe4-c3f4bad626f3

import Theorems.hex_86.hex_5f.Thm_PriceCapacities_UpperBound_theorem_6_1
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution (hTE : TerminalEmbeddingLemma) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ 2 * min (Real.sqrt k) ε⁻¹) * plog (k / ε) ^ C :=
  PriceCapacities.UpperBound.theorem_6_1 hTE PriceCapacities.UpperBound.proposition_5_7
