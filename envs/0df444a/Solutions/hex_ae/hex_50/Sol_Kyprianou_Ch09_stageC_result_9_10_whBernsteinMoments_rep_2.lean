-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T02:35:41.273457+00:00
-- url     : https://prove2.me/submissions/dec4c0a9-2933-4b92-99f6-3c96d85de0bf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
import Theorems.hex_2d.hex_3f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_laplaceFactorisation
import Theorems.hex_98.hex_16.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_cmDensity
import Theorems.hex_41.hex_72.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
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
          (∫ pair, (Kyprianou.Ch09.B1.expMaximum X e pair) ^ j ∂(P.prod ν)) =
            (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨hMeas, hnn, -, -⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨_a, rho0, _ha0, _ha1, hmass, _hsupp, _hLap, hsurv⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensity
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
      (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_laplaceFactorisation
        P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ)
  exact Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
    (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) rho0 n hMeas hnn hmass hsurv
    (fun j hj1 hjn =>
      Kyprianou.Ch09.stageC_result_9_10_appellPowerIntegrable
        (P.prod ν) (Kyprianou.Ch09.B1.expMaximum X e) n Q hQ j hj1 hjn)
