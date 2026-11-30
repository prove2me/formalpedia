-- Prove2me | solution 1 for FoundationsML.MultiClass.envelope_truncation_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:54:10.807509+00:00
-- url     : https://prove2.me/submissions/f6281231-d06c-48de-a4c6-c82e2ea7ed39

import Mathlib

open MeasureTheory Filter Topology

namespace KPTRAux

lemma trunc_diff_le (M : ℝ) (hM : 0 ≤ M) (a F : ℝ) (haF : |a| ≤ F) :
    |a - max (-M) (min M a)| ≤ Set.indicator {x : ℝ | M < x} id F := by
  by_cases h : |a| ≤ M
  · have h1 : max (-M) (min M a) = a := by
      rw [abs_le] at h
      rw [min_eq_right h.2, max_eq_right h.1]
    rw [h1, sub_self, abs_zero]
    by_cases hF : M < F
    · simp [Set.indicator, hF]; linarith [abs_nonneg a]
    · simp [Set.indicator, hF]
  · push Not at h
    have hF : M < F := lt_of_lt_of_le h haF
    simp only [Set.indicator, Set.mem_setOf_eq, hF, if_true, id]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha] at h haF
      rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_neg ha] at h haF
      rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      linarith

end KPTRAux

theorem solution {S : Type} [MeasurableSpace S] (μ ν : Measure S) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (f F : S → ℝ) (hf : Measurable f) (hFm : Measurable F)
    (hFμ : Integrable F μ) (hFν : Integrable F ν) (hfF : ∀ x, |f x| ≤ F x) :
    (∀ M : ℝ, 0 ≤ M →
      |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤
        |∫ x, max (-M) (min M (f x)) ∂ν - ∫ x, max (-M) (min M (f x)) ∂μ| +
          ∫ x, Set.indicator {x | M < F x} F x ∂ν + ∫ x, Set.indicator {x | M < F x} F x ∂μ) ∧
    Tendsto (fun M : ℝ => ∫ x, Set.indicator {x | M < F x} F x ∂μ) atTop (𝓝 0) := by
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF x)
  have hind : ∀ M : ℝ, Set.indicator {x | M < F x} F = fun x => Set.indicator {y : ℝ | M < y} id (F x) := by
    intro M; funext x; simp [Set.indicator]
  constructor
  · intro M hM
    set g : S → ℝ := fun x => max (-M) (min M (f x)) with hg
    have hgm : Measurable g := (measurable_const.max (measurable_const.min hf))
    have hgb : ∀ x, ‖g x‖ ≤ M := by
      intro x; rw [Real.norm_eq_abs, abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hgμ : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable M (Eventually.of_forall hgb)
    have hgν : Integrable g ν := Integrable.of_bound hgm.aestronglyMeasurable M (Eventually.of_forall hgb)
    have hfμ : Integrable f μ := hFμ.mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF x)
    have hfν : Integrable f ν := hFν.mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF x)
    have hsetm : MeasurableSet {x | M < F x} := measurableSet_lt measurable_const hFm
    have hIμ : Integrable (Set.indicator {x | M < F x} F) μ := hFμ.indicator hsetm
    have hIν : Integrable (Set.indicator {x | M < F x} F) ν := hFν.indicator hsetm
    have hpt : ∀ x, |f x - g x| ≤ Set.indicator {x | M < F x} F x := by
      intro x; rw [hind]; exact KPTRAux.trunc_diff_le M hM (f x) (F x) (hfF x)
    have hbound : ∀ (ρ : Measure S), Integrable f ρ → Integrable g ρ →
        Integrable (Set.indicator {x | M < F x} F) ρ →
        |∫ x, f x ∂ρ - ∫ x, g x ∂ρ| ≤ ∫ x, Set.indicator {x | M < F x} F x ∂ρ := by
      intro ρ h1 h2 h3
      rw [← integral_sub h1 h2]
      calc |∫ x, (f x - g x) ∂ρ| ≤ ∫ x, |f x - g x| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ x, Set.indicator {x | M < F x} F x ∂ρ :=
          integral_mono (h1.sub h2).abs h3 hpt
    have b1 := hbound ν hfν hgν hIν
    have b2 := hbound μ hfμ hgμ hIμ
    have : ∫ x, f x ∂ν - ∫ x, f x ∂μ = (∫ x, g x ∂ν - ∫ x, g x ∂μ) +
        (∫ x, f x ∂ν - ∫ x, g x ∂ν) - (∫ x, f x ∂μ - ∫ x, g x ∂μ) := by ring
    rw [this]
    calc |(∫ x, g x ∂ν - ∫ x, g x ∂μ) + (∫ x, f x ∂ν - ∫ x, g x ∂ν) -
          (∫ x, f x ∂μ - ∫ x, g x ∂μ)|
        ≤ |∫ x, g x ∂ν - ∫ x, g x ∂μ| + |∫ x, f x ∂ν - ∫ x, g x ∂ν| +
            |∫ x, f x ∂μ - ∫ x, g x ∂μ| := by
          have := abs_sub (∫ x, g x ∂ν - ∫ x, g x ∂μ + (∫ x, f x ∂ν - ∫ x, g x ∂ν))
            (∫ x, f x ∂μ - ∫ x, g x ∂μ)
          have := abs_add_le (∫ x, g x ∂ν - ∫ x, g x ∂μ) (∫ x, f x ∂ν - ∫ x, g x ∂ν)
          linarith
      _ ≤ _ := by linarith
  · -- dominated convergence
    have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂μ := by simp
    rw [h0]
    apply tendsto_integral_filter_of_dominated_convergence F
    · exact Eventually.of_forall fun M =>
        (hFm.indicator (measurableSet_lt measurable_const hFm)).aestronglyMeasurable
    · refine Eventually.of_forall fun M => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      by_cases h : M < F x
      · simp [Set.indicator, h, abs_of_nonneg (hF0 x)]
      · simp [Set.indicator, h, hF0 x]
    · exact hFμ
    · refine Eventually.of_forall fun x => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (F x)] with M hM
      have : ¬ (M < F x) := not_lt.2 hM
      simp [Set.indicator, this]
