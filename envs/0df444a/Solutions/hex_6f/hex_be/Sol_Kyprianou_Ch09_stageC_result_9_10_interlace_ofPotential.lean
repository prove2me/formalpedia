-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_interlace_ofPotential
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:08:51.132382+00:00
-- url     : https://prove2.me/submissions/d69bc983-3c68-4084-b7fb-0f66b04bd71c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_41.hex_ca.Thm_Kyprianou_Ch09_stageC_result_9_10_appellSigns_ofPotential
import Theorems.hex_11.hex_35.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_of_signs
import Theorems.hex_bf.hex_ae.Thm_Kyprianou_Ch09_stageC_result_9_10_expMaximum_nonneg_ae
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
      (Kyprianou.Ch09.B1.expMaximum X e) n Q)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) ∧
      U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ →
        (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ)),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
      0 < (Q (n - 1)).eval t := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ hBern'
  obtain ⟨a0, d0, νH, κ, U, ha0, hd0, hνH0, hνHint, hκrep, hident, hU0, hUlap⟩ := hBern'
  have hY0 : ∀ᵐ pair ∂(P.prod ν), 0 ≤ Kyprianou.Ch09.B1.expMaximum X e pair :=
    Kyprianou.Ch09.stageC_result_9_10_expMaximum_nonneg_ae P ν F X e hX
  have hsign : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (Q j).eval 0 ≤ 0 :=
    Kyprianou.Ch09.stageC_result_9_10_appellSigns_ofPotential
      (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) n Q hn hY0 hQ
      ⟨a0, d0, νH, κ, ha0, hd0, hνH0, hνHint, hκrep, hident⟩
  exact Kyprianou.Ch09.stageC_result_9_10_interlace_of_signs
    (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) n Q hn hQ hsign
