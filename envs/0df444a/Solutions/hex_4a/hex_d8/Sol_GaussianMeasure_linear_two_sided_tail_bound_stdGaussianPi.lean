-- Prove2me | solution 1 for GaussianMeasure.linear_two_sided_tail_bound_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:41.127411+00:00
-- url     : https://prove2.me/submissions/fbe41b28-45ad-49ee-b4ed-da2a34535263

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_ac.hex_70.Thm_GaussianMeasure_linear_tail_bound_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ |∑ i, a i * w i|}).toReal ≤
      2 * exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  -- The two-sided bound follows from union bound on positive and negative tails
  -- Note: u ≤ |x| ↔ (u ≤ x ∨ u ≤ -x) when u > 0
  have h_union : {w : Fin n → ℝ | u ≤ |∑ i, a i * w i|} ⊆
      {w | u ≤ ∑ i, a i * w i} ∪ {w | u ≤ -(∑ i, a i * w i)} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases le_or_gt 0 (∑ i, a i * w i) with h | h
    · left
      rwa [abs_of_nonneg h] at hw
    · right
      rwa [abs_of_neg h] at hw
  -- Bound by sum of two one-sided bounds
  calc (stdGaussianPi n {w | u ≤ |∑ i, a i * w i|}).toReal
      ≤ (stdGaussianPi n ({w | u ≤ ∑ i, a i * w i} ∪ {w | u ≤ -(∑ i, a i * w i)})).toReal := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono h_union
    _ ≤ (stdGaussianPi n {w | u ≤ ∑ i, a i * w i}).toReal +
        (stdGaussianPi n {w | u ≤ -(∑ i, a i * w i)}).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        apply ENNReal.toReal_mono
        · exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
        · exact measure_union_le _ _
    _ ≤ exp (-u^2 / (2 * ∑ i, (a i)^2)) + exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
          apply add_le_add
          · exact linear_tail_bound_stdGaussianPi a u hu ha
          · -- For the negative, use symmetry: -⟨a,w⟩ = ⟨-a,w⟩
            have ha' : ∑ i, (-a i)^2 = ∑ i, (a i)^2 := by simp
            have h_bound := linear_tail_bound_stdGaussianPi (fun i => -a i) u hu (ha' ▸ ha)
            have hset :
                {w : Fin n → ℝ | u ≤ -(∑ i, a i * w i)} =
                  {w : Fin n → ℝ | u ≤ ∑ i, (-a i) * w i} := by
              ext w
              simp [Finset.sum_neg_distrib]
            rw [hset]
            simpa [ha'] using h_bound
    _ = 2 * exp (-u^2 / (2 * ∑ i, (a i)^2)) := by ring
end GaussianMeasure
