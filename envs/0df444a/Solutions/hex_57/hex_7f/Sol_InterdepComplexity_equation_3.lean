-- Prove2me | solution 1 for InterdepComplexity.equation_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:49:13.682535+00:00
-- url     : https://prove2.me/submissions/43c53be2-dd2a-4739-a292-ecea1f12112e

import Mathlib
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity.Eq3
open InterdepComplexity

theorem main (u v : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    1 / conflictF u v ≤ conflictF (1 / u) (1 / v) ∧
      conflictF (1 / u) (1 / v) ≤ min (1 / u) (1 / v) := by
  by_cases h11 : u = 1 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simp [conflictF]
  · have hpos : 0 < u + v - 2 * u * v := by
      rcases not_and_or.mp h11 with h | h
      · have : u < 1 := lt_of_le_of_ne hu1 h
        nlinarith
      · have : v < 1 := lt_of_le_of_ne hv1 h
        nlinarith
    have hneg : u + v - 2 < 0 := by nlinarith
    have hneg2 : u * v - 1 < 0 := by nlinarith
    have hf : conflictF u v = (u * v - 1) / (u + v - 2) := by simp [conflictF, h11]
    have h11' : ¬ (1 / u = 1 ∧ 1 / v = 1) := by
      rintro ⟨h1, h2⟩
      apply h11
      constructor
      · field_simp at h1; linarith
      · field_simp at h2; linarith
    have hg : conflictF (1 / u) (1 / v) = (1 - u * v) / (u + v - 2 * u * v) := by
      simp only [conflictF, h11', if_false]
      field_simp
      ring
    rw [hf, hg]
    refine ⟨?_, le_min ?_ ?_⟩
    · have e : 1 / ((u * v - 1) / (u + v - 2)) = (2 - u - v) / (1 - u * v) := by
        rw [one_div_div, div_eq_div_iff hneg2.ne (by linarith)]; ring
      rw [e, div_le_div_iff₀ (by linarith) hpos]
      nlinarith [sq_nonneg (u + v - 1 - u * v)]
    · rw [div_le_div_iff₀ hpos hu]; nlinarith [sq_nonneg (1 - u), mul_pos hv hu]
    · rw [div_le_div_iff₀ hpos hv]; nlinarith [sq_nonneg (1 - v), mul_pos hv hu]

end InterdepComplexity.Eq3

open InterdepComplexity in
theorem solution (u v : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    1 / conflictF u v ≤ conflictF (1 / u) (1 / v) ∧
      conflictF (1 / u) (1 / v) ≤ min (1 / u) (1 / v) :=
  InterdepComplexity.Eq3.main u v hu hu1 hv hv1
