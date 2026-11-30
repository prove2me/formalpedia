-- Prove2me | solution 1 for SortingCounterexamples.Optimal.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:21.437145+00:00
-- url     : https://prove2.me/submissions/1dadff16-1449-4db6-8c46-f0dfea19b9d8

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol
import Theorems.hex_8c.hex_80.Thm_SortingCounterexamples_Optimal_LB_nlogn_bound
import Theorems.hex_df.hex_47.Thm_SortingCounterexamples_Optimal_LB_nk_bound

open MeasureTheory
open scoped ENNReal

open SortingCounterexamples.Optimal

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L : Ω → DetLearner n), IsRandomizedLearner L →
        ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ k ∧
          ENNReal.ofReal (c * rate n k) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ := by
  refine ⟨1 / 18, by norm_num, ?_⟩
  intro n hn k Ω _ μ _ L hL
  have hB : ((n + 1) * (k + 1) / 2 : ℝ≥0∞) = ENNReal.ofReal (((n:ℝ) + 1) * ((k:ℝ) + 1) / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by positivity)]
    congr 1
    · congr 1
      · rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
      · rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    · simp
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrate : (1 / 18 : ℝ) * rate n k ≤
      max ((n:ℝ) * Real.log n / 16) (((n:ℝ) + 1) * ((k:ℝ) + 1) / 2) := by
    unfold rate
    have h1 : (n:ℝ) * Real.log n / 16 ≤ max ((n:ℝ) * Real.log n / 16) (((n:ℝ) + 1) * ((k:ℝ) + 1) / 2) :=
      le_max_left _ _
    have h2 : ((n:ℝ) + 1) * ((k:ℝ) + 1) / 2 ≤ max ((n:ℝ) * Real.log n / 16) (((n:ℝ) + 1) * ((k:ℝ) + 1) / 2) :=
      le_max_right _ _
    have h3 : (n:ℝ) * k ≤ ((n:ℝ) + 1) * ((k:ℝ) + 1) := by
      have : (0:ℝ) ≤ n := by positivity
      have : (0:ℝ) ≤ k := by positivity
      nlinarith
    linarith
  rcases le_total (((n:ℝ) + 1) * ((k:ℝ) + 1) / 2) ((n:ℝ) * Real.log n / 16) with hc | hc
  · obtain ⟨σ, O, hadm, hb⟩ := LB.nlogn_bound n hn Ω μ L hL
    refine ⟨σ, O, ?_, ?_⟩
    · intro L' t h hh
      have := hadm L' t h hh
      omega
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hb
      rw [max_eq_left hc] at hrate
      exact hrate
  · obtain ⟨σ, O, hadm, hb⟩ := LB.nk_bound n hn k Ω μ L hL
    refine ⟨σ, O, hadm, ?_⟩
    refine le_trans ?_ hb
    rw [hB]
    apply ENNReal.ofReal_le_ofReal
    rw [max_eq_right hc] at hrate
    exact hrate
