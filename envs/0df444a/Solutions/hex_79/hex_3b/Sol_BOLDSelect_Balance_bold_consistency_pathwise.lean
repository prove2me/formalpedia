-- Prove2me | solution 1 for BOLDSelect.Balance.bold_consistency_pathwise
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:18:57.928564+00:00
-- url     : https://prove2.me/submissions/d4f38be5-3f0c-4017-9916-563722495772
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_58.hex_c3.Thm_BOLDSelect_Balance_bold_consistency_or_degenerate
import Theorems.hex_5e.hex_b2.Thm_BOLDSelect_Balance_bold_no_degenerate_limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs) :
    ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop := by
  rcases bold_consistency_or_degenerate hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN θ0 hθ0
      xs hxs with h | h
  · exact h
  · exact absurd h (bold_no_degenerate_limit hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN
      θ0 hθ0 xs hxs)
