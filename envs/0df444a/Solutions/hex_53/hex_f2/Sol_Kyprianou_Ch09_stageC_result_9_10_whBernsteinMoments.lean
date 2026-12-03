-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T01:03:43.288093+00:00
-- url     : https://prove2.me/submissions/f942a3c1-6172-4f0c-b99f-30592e73d8f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_ae.hex_50.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep
import Theorems.hex_0b.hex_b0.Thm_Kyprianou_Ch09_stageC_result_9_10_appellPowerIntegrable
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          Integrable (fun pair => (Kyprianou.Ch09.B1.expMaximum X e pair) ^ j)
            (P.prod ν)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          (∫ pair, (Kyprianou.Ch09.B1.expMaximum X e pair) ^ j ∂(P.prod ν)) =
            (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨ρ, hmass, hIntOn, hId⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  refine ⟨ρ, hmass, hIntOn, ?_, hId⟩
  intro j hj1 hjn
  exact Kyprianou.Ch09.stageC_result_9_10_appellPowerIntegrable
    (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) n Q hQ j hj1 hjn
