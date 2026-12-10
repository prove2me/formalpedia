-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.simplex_max_bound_domination
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:05:33.228842+00:00
-- url     : https://prove2.me/submissions/31c54126-bb37-4a46-8b68-c67f412f3c77

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (k_simp k_para : Int) (hs : 0 < k_simp) (hp : 0 < k_para) :
    0 < max k_simp k_para ∧ k_simp ≤ max k_simp k_para ∧ k_para ≤ max k_simp k_para := by
  refine ⟨?_, le_max_left _ _, le_max_right _ _⟩
  exact lt_max_of_lt_left hs
