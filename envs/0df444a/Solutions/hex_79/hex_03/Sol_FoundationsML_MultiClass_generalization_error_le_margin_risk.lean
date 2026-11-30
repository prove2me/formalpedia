-- Prove2me | solution 1 for FoundationsML.MultiClass.generalization_error_le_margin_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:23:22.126038+00:00
-- url     : https://prove2.me/submissions/ac984eb4-2911-4ca9-8e38-7e6c913fb11a

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open MeasureTheory FoundationsML.MultiClass

namespace GERisk

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (s t : ℝ) :
    |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t| := by
  -- Φρ = clamp(1 - x/ρ, 0, 1)
  have key : ∀ x, MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
    intro x
    unfold MarginLossFunction
    split_ifs with h1 h2
    · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
      rw [min_eq_left (by linarith)]
      simp
    · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
      have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [key, key]
  have h1 : |max 0 (min 1 (1 - s / ρ)) - max 0 (min 1 (1 - t / ρ))| ≤
      |(1 - s / ρ) - (1 - t / ρ)| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_min_sub_min_le_max (1:ℝ) (1 - s / ρ) 1 (1 - t / ρ)
    simpa using this
  calc _ ≤ |(1 - s / ρ) - (1 - t / ρ)| := h1
    _ = (1 / ρ) * |s - t| := by
      rw [show (1 - s / ρ) - (1 - t / ρ) = (t - s) / ρ by ring, abs_div, abs_of_pos hρ,
        abs_sub_comm]
      ring

lemma mlf_measurable (ρ : ℝ) (hρ : 0 < ρ) : Measurable (MarginLossFunction ρ) := by
  have : LipschitzWith (Real.toNNReal (1 / ρ)) (MarginLossFunction ρ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact mlf_lip ρ hρ s t
  exact this.continuous.measurable

lemma risk_le_integral {X : Type*} [MeasurableSpace X] {Y : Type*} (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Y) (h : X × Y → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  unfold GeneralizationError
  have hs : MeasurableSet {x | MarginFunction h x (f x) ≤ 0} :=
    measurableSet_le hmeas measurable_const
  rw [show (D {x | MarginFunction h x (f x) ≤ 0}).toReal = D.real {x | MarginFunction h x (f x) ≤ 0}
    from rfl, ← integral_indicator_one hs]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hs)
  · exact Integrable.of_mem_Icc 0 1 ((mlf_measurable ρ hρ).comp hmeas).aemeasurable
      (ae_of_all _ fun x => mlf_mem ρ hρ _)
  · intro x
    by_cases hx : x ∈ {x | MarginFunction h x (f x) ≤ 0}
    · rw [Set.indicator_of_mem hx]
      have hx' : MarginFunction h x (f x) ≤ 0 := hx
      simp [MarginLossFunction, hx']
    · rw [Set.indicator_of_notMem hx]
      exact (mlf_mem ρ hρ _).1


end GERisk

open GERisk in
theorem solution {X Y : Type*} [MeasurableSpace X]
    (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Y) (h : X × Y → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    (∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ MarginLossFunction ρ u ∧
      MarginLossFunction ρ u ≤ 1) ∧
    (∀ s t : ℝ, |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t|) ∧
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  refine ⟨fun u => ⟨?_, (mlf_mem ρ hρ u).2⟩, mlf_lip ρ hρ, risk_le_integral D ρ hρ f h hmeas⟩
  split_ifs with hu
  · simp [MarginLossFunction, hu]
  · exact (mlf_mem ρ hρ u).1
