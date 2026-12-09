-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:37.508977+00:00
-- url     : https://prove2.me/submissions/a1ae43ab-44bd-4e88-81c6-f9e476c77b8a

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    let μ := (dividendMeasure D ω).restrict (Icc 0 T)
    μ univ ≤ ENNReal.ofReal (D (T+1).toNNReal ω) ∧
    IsFiniteMeasure μ ∧
    ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      μ (Ico a b) = dividendMeasure D ω (Ico a b) := by
  dsimp only
  let μ := dividendMeasure D ω
  have H := dividendMeasure_Ico_zero_eq_dividendValue D hD ω (T+1).toNNReal
  rw [Real.coe_toNNReal _ (by linarith)] at H
  have hmass : (μ.restrict (Icc 0 T)) univ ≤ ENNReal.ofReal (D (T+1).toNNReal ω) := by
    rw [Measure.restrict_apply_univ, ← H]
    apply measure_mono
    exact fun s hs => ⟨hs.1,by linarith [hs.2]⟩
  refine ⟨hmass,⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  intro a b ha hb
  rw [Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr]
  exact fun s hs => ⟨ha.trans hs.1,hs.2.le.trans hb⟩
