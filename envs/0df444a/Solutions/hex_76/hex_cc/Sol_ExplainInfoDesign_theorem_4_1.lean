-- Prove2me | solution 1 for ExplainInfoDesign.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:35:10.588071+00:00
-- url     : https://prove2.me/submissions/abca97fa-7141-47f8-9ca5-bd1a4f6fa5be

import Theorems.hex_eb.hex_fa.Thm_ExplainInfoDesign_theorem_4_1_lower
import Theorems.hex_e1.hex_0e.Thm_ExplainInfoDesign_theorem_4_1_upper
open MeasureTheory Set ExplainInfoDesign

theorem solution (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : m + 1 ≤ K) :
    (∀ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
        IsContinuousPrior (cube m) F → IsUtility (cube m) u →
          OPT F u K ≤ ((m : ℝ) + 1) * OPTconvex (cube m) F u K) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
        IsContinuousPrior (cube m) F ∧ IsUtility (cube m) u ∧ 0 < OPT F u K ∧
          OPTconvex (cube m) F u K ≤ (1 / ((m : ℝ) + 1) + ε) * OPT F u K) :=
  ⟨fun F u hF hu => theorem_4_1_lower m hm K (by omega) F u hF hu,
   fun ε hε => theorem_4_1_upper m hm K hK ε hε⟩
