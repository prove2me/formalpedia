-- Prove2me | solution 1 for ExplainInfoDesign.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:35:12.942726+00:00
-- url     : https://prove2.me/submissions/d400fa8c-c842-45ce-8073-215d41c51a88

import Theorems.hex_ee.hex_2b.Thm_ExplainInfoDesign_theorem_3_2_lower
import Theorems.hex_f0.hex_f8.Thm_ExplainInfoDesign_theorem_3_2_upper
open MeasureTheory Set ExplainInfoDesign

theorem solution :
    (∀ u : ℝ → ℝ, IsUtility stateInterval u → ∀ K K' : ℕ, 2 ≤ K → 3 * K ≤ 2 * K' →
        (2 / 3 : ℝ) * OPT unifUnit u K ≤ OPTpart unifUnit u K') ∧
    (∃ u : ℝ → ℝ, IsUtility stateInterval u ∧ ∀ K K' : ℕ, 2 ≤ K → 3 ≤ K' →
        0 < OPT unifUnit u K ∧ OPTpart unifUnit u K' ≤ (2 / 3 : ℝ) * OPT unifUnit u K) :=
  ⟨fun u hu K K' hK hK' => theorem_3_2_lower u hu K K' hK hK', theorem_3_2_upper⟩
