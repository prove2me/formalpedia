-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pics_finite_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:29:39.287446+00:00
-- url     : https://prove2.me/submissions/4a8d2992-cc48-4283-8386-a003b539f011

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_33.hex_09.Thm_BOLDSelect_Balance_normal_pairwise_chernoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (N : Fin M → ℕ) (hN : ∀ x, 0 < N x) :
    P {ω | ∃ x, x ≠ xstar ∧ (∑ k ∈ Finset.range (N xstar), W xstar k ω) / N xstar ≤
        (∑ k ∈ Finset.range (N x), W x k ω) / N x} ≤
      ∑ x ∈ Finset.univ.erase xstar, ENNReal.ofReal (Real.exp (-((μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / N xstar + (s x : ℝ) / N x))))) := by
  have hset : {ω | ∃ x, x ≠ xstar ∧ (∑ k ∈ Finset.range (N xstar), W xstar k ω) / N xstar ≤
        (∑ k ∈ Finset.range (N x), W x k ω) / N x} =
      ⋃ x ∈ Finset.univ.erase xstar, {ω | (∑ k ∈ Finset.range (N xstar), W xstar k ω) /
        N xstar ≤ (∑ k ∈ Finset.range (N x), W x k ω) / N x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  have hx' : x ≠ xstar := (Finset.mem_erase.1 hx).1
  exact normal_pairwise_chernoff P Fam s hs hFam μ W hW xstar x (Ne.symm hx')
    (hxstar x hx').le (N xstar) (N x) (hN xstar) (hN x)


