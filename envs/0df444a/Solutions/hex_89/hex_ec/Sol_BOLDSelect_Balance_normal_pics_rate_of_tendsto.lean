-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pics_rate_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:48:14.218399+00:00
-- url     : https://prove2.me/submissions/4f702536-b851-4ff1-8cb7-f0aa1c1aea31

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_09.hex_75.Thm_BOLDSelect_Balance_normal_pairwise_ldp_of_tendsto
import Theorems.hex_f3.hex_ab.Thm_BOLDSelect_Balance_pics_rate_eq_min_pairwise

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)))) := by
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  set p : {x : Fin M // x ≠ xstar} → ℕ → ℝ := fun x n =>
    P.real {ω | (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
      (∑ k ∈ Finset.range (N x n), W x k ω) / N x n} with hp
  set r : {x : Fin M // x ≠ xstar} → ℝ := fun x => (μ xstar - μ x) ^ 2 /
    (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) with hr
  have hrate : ∀ x, Tendsto (fun n : ℕ => -Real.log (p x n) / n) atTop (𝓝 (r x)) := fun x =>
    normal_pairwise_ldp_of_tendsto P Fam s hs hFam μ W hW xstar x.1 (Ne.symm x.2)
      (hxstar x.1 x.2) (N xstar) (N x.1) (α xstar) (α x.1) (hα xstar) (hα x.1) (hN xstar)
      (hN x.1)
  have hrpos : ∀ x, 0 < r x := by
    intro x
    have h1 : 0 < μ xstar - μ x.1 := by linarith [hxstar x.1 x.2]
    have := hs xstar; have := hs x.1; have := hα xstar; have := hα x.1
    simp only [hr]; positivity
  refine pics_rate_eq_min_pairwise p _ r ?_ ?_ ?_ hrate
  · intro x
    have hev := (hrate x).eventually (lt_mem_nhds (half_lt_self (hrpos x)))
    filter_upwards [hev] with n hn
    have h0 : 0 ≤ p x n := measureReal_nonneg
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : p x n = 0 := h.symm
      rw [h', Real.log_zero, neg_zero, zero_div] at hn
      linarith [hrpos x]
  · intro x
    refine Eventually.of_forall fun n => measureReal_mono ?_
    intro ω hω
    exact ⟨x.1, x.2, hω⟩
  · refine Eventually.of_forall fun n => ?_
    have hset : {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n} =
        ⋃ x : {x : Fin M // x ≠ xstar}, {ω | (∑ k ∈ Finset.range (N xstar n), W xstar k ω) /
          N xstar n < (∑ k ∈ Finset.range (N x n), W x k ω) / N x n} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [hset]
    exact measureReal_iUnion_fintype_le _


