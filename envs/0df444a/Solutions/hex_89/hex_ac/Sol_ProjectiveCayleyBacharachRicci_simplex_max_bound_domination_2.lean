-- Prove2me | solution 2 for ProjectiveCayleyBacharachRicci.simplex_max_bound_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:05:57.799369+00:00
-- url     : https://prove2.me/submissions/6aefd65d-b0bf-4215-abaf-e0039b0c4e98

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (k_simp k_para : Int) (hs : 0 < k_simp) (hp : 0 < k_para) :
    0 < max k_simp k_para ∧ k_simp ≤ max k_simp k_para ∧ k_para ≤ max k_simp k_para := by
  omega
