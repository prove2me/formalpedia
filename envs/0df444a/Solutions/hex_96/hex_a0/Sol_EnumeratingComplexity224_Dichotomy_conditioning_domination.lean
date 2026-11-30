-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.conditioning_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:15.447992+00:00
-- url     : https://prove2.me/submissions/ad519d82-09eb-4ff6-88cb-51ccb510824d

import Theorems.hex_e8.hex_aa.Thm_EnumeratingComplexity224_Dichotomy_exists_aux_eraser

open EnumeratingComplexity224.Dichotomy

theorem solution (p q : Machine)
    (hp : OptimalRandom p) (hq : OptimalConditional q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set ℕ) (y : Word),
      ENNReal.ofReal c * probability p S [] ≤ probability q S y := by
  obtain ⟨a, ha⟩ := exists_aux_eraser p
  obtain ⟨c, hc, hdom⟩ := hq a
  refine ⟨c, hc, fun S y => ?_⟩
  have h : probability a S y = probability p S [] := by
    unfold probability
    congr 1
    ext w
    simp [ha y w]
  rw [← h]
  exact hdom S y
