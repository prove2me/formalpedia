-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.poi_eq11_hellinger_le_triangular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:37.329561+00:00
-- url     : https://prove2.me/submissions/c42d40d3-2c55-495c-b158-2f8d93be4cc1

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius



theorem poi_p11 (ι : Type) [Fintype ι] (r q : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, (Real.sqrt (r i)-Real.sqrt (q i))^2) ≤ ∑ i, triangularCost (q i) (r i) := by
  apply Finset.sum_le_sum
  intro i _
  have a := Real.sqrt_nonneg (r i)
  have b := Real.sqrt_nonneg (q i)
  have ha := Real.sq_sqrt (hr i)
  have hb := Real.sq_sqrt (hq i)
  unfold triangularCost
  rcases eq_or_lt_of_le (add_nonneg (hr i) (hq i)) with h | h
  · have h1 : r i = 0 := by linarith [hr i, hq i]
    have h2 : q i = 0 := by linarith [hr i, hq i]
    simp [h1, h2]
  · rw [le_div_iff₀ h]
    have : (r i - q i)^2 = (Real.sqrt (r i) - Real.sqrt (q i))^2 * (Real.sqrt (r i) + Real.sqrt (q i))^2 := by
      rw [show (Real.sqrt (r i) - Real.sqrt (q i))^2 * (Real.sqrt (r i) + Real.sqrt (q i))^2
        = ((Real.sqrt (r i))^2 - (Real.sqrt (q i))^2)^2 by ring, ha, hb]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg a b]


end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius

theorem solution (ι : Type) [Fintype ι] (r q : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, (Real.sqrt (r i)-Real.sqrt (q i))^2) ≤ ∑ i, triangularCost (q i) (r i) :=
  poi_p11 ι r q hr hq
