-- Prove2me | solution 1 for NSChernoff.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:25:11.206144+00:00
-- url     : https://prove2.me/submissions/a497a77b-4dc0-4697-b664-8a96e5c3ec15

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory NSChernoff
open scoped ENNReal

private lemma isTestFn_mlTestOf {Ω : Type*} [MeasurableSpace Ω]
    (p0 p1 : Ω → ℝ≥0∞) (hp0 : Measurable p0) (hp1 : Measurable p1) :
    IsTestFn (mlTestOf p0 p1) := by
  refine ⟨?_, fun ω => ?_⟩
  · unfold mlTestOf
    exact Measurable.ite (measurableSet_lt hp0 hp1) measurable_const measurable_const
  · unfold mlTestOf
    split_ifs <;> norm_num

private lemma testErr_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P0 P1 μ : Measure Ω} {p0 p1 : Ω → ℝ≥0∞}
    (hp0 : Measurable p0) (hp1 : Measurable p1)
    (hP0 : P0 = μ.withDensity p0) (hP1 : P1 = μ.withDensity p1)
    {φ : Ω → ℝ} (hφ : Measurable φ) :
    testErr P0 P1 φ =
      2⁻¹ * ∫⁻ ω, (p0 ω * ENNReal.ofReal (φ ω) + p1 ω * ENNReal.ofReal (1 - φ ω)) ∂μ := by
  have h1 : Measurable (fun ω => ENNReal.ofReal (φ ω)) := ENNReal.measurable_ofReal.comp hφ
  have h2 : Measurable (fun ω => ENNReal.ofReal (1 - φ ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hφ)
  unfold testErr
  rw [hP0, hP1, lintegral_withDensity_eq_lintegral_mul μ hp0 h1,
    lintegral_withDensity_eq_lintegral_mul μ hp1 h2]
  congr 1
  rw [← lintegral_add_left (hp0.mul h1)]
  rfl

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (μ : Measure Ω) (p0 p1 : Ω → ℝ≥0∞) (hp0 : Measurable p0) (hp1 : Measurable p1)
    (hP0 : P0 = μ.withDensity p0) (hP1 : P1 = μ.withDensity p1) :
    bayesErr P0 P1 = testErr P0 P1 (mlTestOf p0 p1) ∧
      testErr P0 P1 (mlTestOf p0 p1) = 2⁻¹ * ∫⁻ ω, min (p0 ω) (p1 ω) ∂μ := by
  have hml_test : IsTestFn (mlTestOf p0 p1) := isTestFn_mlTestOf p0 p1 hp0 hp1
  have hml_eq : testErr P0 P1 (mlTestOf p0 p1) = 2⁻¹ * ∫⁻ ω, min (p0 ω) (p1 ω) ∂μ := by
    rw [testErr_withDensity hp0 hp1 hP0 hP1 hml_test.1]
    congr 1
    apply lintegral_congr
    intro ω
    unfold mlTestOf
    split_ifs with h
    · simp [min_eq_left h.le]
    · simp [min_eq_right (le_of_not_gt h)]
  refine ⟨?_, hml_eq⟩
  apply le_antisymm
  · exact iInf₂_le (mlTestOf p0 p1) hml_test
  · refine le_iInf₂ fun φ hφ => ?_
    rw [hml_eq, testErr_withDensity hp0 hp1 hP0 hP1 hφ.1]
    gcongr with ω
    have h0 : 0 ≤ φ ω := (hφ.2 ω).1
    have h1 : 0 ≤ 1 - φ ω := sub_nonneg.mpr (hφ.2 ω).2
    have hsum : ENNReal.ofReal (φ ω) + ENNReal.ofReal (1 - φ ω) = 1 := by
      rw [← ENNReal.ofReal_add h0 h1, add_sub_cancel, ENNReal.ofReal_one]
    calc min (p0 ω) (p1 ω)
        = min (p0 ω) (p1 ω) * 1 := (mul_one _).symm
      _ = min (p0 ω) (p1 ω) * (ENNReal.ofReal (φ ω) + ENNReal.ofReal (1 - φ ω)) := by
            rw [hsum]
      _ = min (p0 ω) (p1 ω) * ENNReal.ofReal (φ ω) +
            min (p0 ω) (p1 ω) * ENNReal.ofReal (1 - φ ω) := mul_add _ _ _
      _ ≤ p0 ω * ENNReal.ofReal (φ ω) + p1 ω * ENNReal.ofReal (1 - φ ω) := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
