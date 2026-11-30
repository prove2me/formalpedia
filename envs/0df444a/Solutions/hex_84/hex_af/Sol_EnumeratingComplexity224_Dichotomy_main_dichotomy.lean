-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.main_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:17.708591+00:00
-- url     : https://prove2.me/submissions/194fc65d-2577-4654-a7a5-e5da527ccdd8

import Theorems.hex_96.hex_a0.Thm_EnumeratingComplexity224_Dichotomy_conditioning_domination
import Theorems.hex_28.hex_0d.Thm_EnumeratingComplexity224_Dichotomy_process_properties
import Theorems.hex_03.hex_8a.Thm_EnumeratingComplexity224_Dichotomy_not_all_eventually_free
import Theorems.hex_ec.hex_9c.Thm_EnumeratingComplexity224_Dichotomy_infinite_scattering
import Theorems.hex_91.hex_06.Thm_EnumeratingComplexity224_Dichotomy_permanent_freezing
import Theorems.hex_20.hex_ee.Thm_EnumeratingComplexity224_Dichotomy_case_trichotomy

open EnumeratingComplexity224.Dichotomy

theorem solution (m p q : Machine)
    (hm : OptimalDeterministic m) (hp : OptimalRandom p) (hq : OptimalConditional q) :
    ∃ d : ℝ, 0 < d ∧ ∀ (k l : ℕ) (S : Set ℕ),
      ENNReal.ofReal (dyadic k) ≤ probability p S [] →
      complexity m S ≤ (l : ℕ∞) ∨
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ S ∧
        (l : ℕ∞) < complexity m (↑F : Set ℕ) ∧
        ENNReal.ofReal (dyadic k / d) ≤ probability q (↑F : Set ℕ) (pairInput k l) := by
  obtain ⟨c, hc, hcdom⟩ := conditioning_domination p q hp hq
  obtain ⟨N, hN⟩ := (process_properties m p).2.2.2.2.2.2.1
  obtain ⟨cN, hcN, hNdom⟩ := hq N
  refine ⟨max (4 / cN) (1 / c), lt_max_of_lt_left (by positivity), ?_⟩
  intro k l S hR
  have hdpos : 0 < max (4 / cN) (1 / c) := lt_max_of_lt_left (by positivity)
  have hdy : 0 < dyadic k := by unfold dyadic; positivity
  by_cases hD : complexity m S ≤ (l : ℕ∞)
  · exact Or.inl hD
  right
  by_cases hfin : S.Finite
  · -- finite case: F := S
    refine ⟨hfin.toFinset, by simp, ?_, ?_⟩
    · simpa using (not_le.mp hD)
    · have hS : ((hfin.toFinset : Finset ℕ) : Set ℕ) = S := by simp
      rw [hS]
      calc ENNReal.ofReal (dyadic k / max (4 / cN) (1 / c))
          ≤ ENNReal.ofReal (c * dyadic k) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ hdpos]
            have h1 : 1 / c ≤ max (4 / cN) (1 / c) := le_max_right _ _
            have h2 : 1 ≤ c * max (4 / cN) (1 / c) := by
              have := mul_le_mul_of_nonneg_left h1 hc.le
              rwa [mul_one_div_cancel hc.ne'] at this
            nlinarith
        _ = ENNReal.ofReal c * ENNReal.ofReal (dyadic k) := by
            rw [ENNReal.ofReal_mul hc.le]
        _ ≤ ENNReal.ofReal c * probability p S [] := by gcongr
        _ ≤ probability q S (pairInput k l) := hcdom S _
  · have hSinf : S.Infinite := hfin
    obtain ⟨w, hw, hnC⟩ := not_all_eventually_free m p hm hp k l S hSinf hR
    rcases case_trichotomy m p k l w with hA | hB | hC
    · exact absurd (infinite_scattering m p hm hp k l S hSinf hR ⟨w, hw, hA⟩) hD
    · obtain ⟨F, hFS, hFl, hFp⟩ := permanent_freezing m p hm hp k l S hSinf hR ⟨w, hw, hB⟩
      refine ⟨F, hFS, hFl, ?_⟩
      have hprob : probability N (↑F : Set ℕ) (pairInput k l) =
          slowProbability m p k l (↑F : Set ℕ) := by
        unfold probability slowProbability
        congr 1
        ext w'
        simp [hN k l w']
      have key := hNdom (↑F : Set ℕ) (pairInput k l)
      rw [hprob] at key
      calc ENNReal.ofReal (dyadic k / max (4 / cN) (1 / c))
          ≤ ENNReal.ofReal (cN * dyadic (k + 2)) := by
            apply ENNReal.ofReal_le_ofReal
            have hd2 : dyadic (k + 2) = dyadic k / 4 := by
              unfold dyadic; rw [pow_add]; norm_num; ring
            rw [hd2, div_le_iff₀ hdpos]
            have h1 : 4 / cN ≤ max (4 / cN) (1 / c) := le_max_left _ _
            have h2 : 4 ≤ cN * max (4 / cN) (1 / c) := by
              have := mul_le_mul_of_nonneg_left h1 hcN.le
              rwa [mul_div_cancel₀ _ hcN.ne'] at this
            nlinarith
        _ = ENNReal.ofReal cN * ENNReal.ofReal (dyadic (k + 2)) := by
            rw [ENNReal.ofReal_mul hcN.le]
        _ ≤ ENNReal.ofReal cN * slowProbability m p k l (↑F : Set ℕ) := by gcongr
        _ ≤ probability q (↑F : Set ℕ) (pairInput k l) := key
    · exact absurd hC hnC
