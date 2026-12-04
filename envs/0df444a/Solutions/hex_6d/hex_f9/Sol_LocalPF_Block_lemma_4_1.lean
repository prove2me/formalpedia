-- Prove2me | solution 1 for LocalPF.Block.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:44:40.316408+00:00
-- url     : https://prove2.me/submissions/efe3cfb3-c2bb-4a6e-8312-62f0e752efb8

import Mathlib
import Definitions.hex_77.hex_75.Def_LocalPF_Block_Setting

open MeasureTheory
open scoped ENNReal

namespace LocalPF.Block.L41

lemma decomp {S : Type*} [MeasurableSpace S] (ν γ : Measure S)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure γ] (ε : ℝ) (hε : 0 < ε)
    (hν : ∀ A, MeasurableSet A → ENNReal.ofReal ε * γ A ≤ ν A)
    (f : S → ℝ) (hf : Measurable f) (hf1 : ∀ s, |f s| ≤ 1) :
    ε ≤ 1 ∧ ∃ r : ℝ, |r| ≤ 1 - ε ∧ ∫ s, f s ∂ν = r + ε * ∫ s, f s ∂γ := by
  have hle : ENNReal.ofReal ε • γ ≤ ν := by
    rw [Measure.le_iff]; intro A hA; simpa using hν A hA
  have : IsFiniteMeasure (ENNReal.ofReal ε • γ) := isFiniteMeasure_of_le ν hle
  set ρ := ν - ENNReal.ofReal ε • γ with hρ
  have hsum : ρ + ENNReal.ofReal ε • γ = ν := Measure.sub_add_cancel_of_le hle
  have huniv := hν Set.univ MeasurableSet.univ
  simp only [measure_univ, mul_one] at huniv
  have hε1 : ε ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top huniv
    simpa [hε.le] using this
  have hρle : ρ ≤ ν := Measure.sub_le
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le ν hρle
  have hρuniv : ρ Set.univ = ENNReal.ofReal (1 - ε) := by
    have h := congrArg (fun μ : Measure S => μ Set.univ) hsum
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one, ← h,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have hbdd : ∀ μ : Measure S, ∀ s, ‖f s‖ ≤ 1 := fun _ s => by
    simpa [Real.norm_eq_abs] using hf1 s
  have hintν : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall (hbdd ν))
  refine ⟨hε1, ∫ s, f s ∂ρ, ?_, ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := ρ) (C := 1)
      (Filter.Eventually.of_forall (hbdd ρ))
    rw [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    rw [Measure.real, hρuniv, ENNReal.toReal_ofReal (by linarith), one_mul]
  · conv_lhs => rw [← hsum]
    rw [integral_add_measure (hintν.mono_measure hρle) (hintν.mono_measure hle),
      integral_smul_measure, ENNReal.toReal_ofReal hε.le, smul_eq_mul]

end LocalPF.Block.L41

open LocalPF.Block in
theorem solution {S : Type*} [MeasurableSpace S] (ν ν' γ γ' : Measure S)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] [IsProbabilityMeasure γ]
    [IsProbabilityMeasure γ'] (ε : ℝ) (hε : 0 < ε)
    (hν : ∀ A, MeasurableSet A → ENNReal.ofReal ε * γ A ≤ ν A)
    (hν' : ∀ A, MeasurableSet A → ENNReal.ofReal ε * γ' A ≤ ν' A) :
    tv ν ν' ≤ ENNReal.ofReal (2 * (1 - ε)) + ENNReal.ofReal ε * tv γ γ' := by
  unfold tv
  refine iSup₂_le fun f ⟨hf, hf1⟩ => ?_
  obtain ⟨hε1, r, hr, hνf⟩ := L41.decomp ν γ ε hε hν f hf hf1
  obtain ⟨-, r', hr', hνf'⟩ := L41.decomp ν' γ' ε hε hν' f hf hf1
  set d := ∫ s, f s ∂γ - ∫ s, f s ∂γ'
  have key : |∫ s, f s ∂ν - ∫ s, f s ∂ν'| ≤ 2 * (1 - ε) + ε * |d| := by
    rw [hνf, hνf']
    have : r + ε * ∫ s, f s ∂γ - (r' + ε * ∫ s, f s ∂γ') = (r - r') + ε * d := by ring
    rw [this]
    calc |r - r' + ε * d| ≤ |r - r'| + |ε * d| := abs_add_le _ _
      _ ≤ (|r| + |r'|) + ε * |d| := by
          rw [abs_mul, abs_of_pos hε]; gcongr; exact abs_sub _ _
      _ ≤ 2 * (1 - ε) + ε * |d| := by linarith
  calc ENNReal.ofReal |∫ s, f s ∂ν - ∫ s, f s ∂ν'|
      ≤ ENNReal.ofReal (2 * (1 - ε) + ε * |d|) := ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal (2 * (1 - ε)) + ENNReal.ofReal ε * ENNReal.ofReal |d| := by
        rw [← ENNReal.ofReal_mul hε.le]; exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun (g : S → ℝ) (_ : Measurable g ∧ ∀ s, |g s| ≤ 1) =>
          ENNReal.ofReal |∫ s, g s ∂γ - ∫ s, g s ∂γ'|) f ⟨hf, hf1⟩
