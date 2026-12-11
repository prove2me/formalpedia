-- Prove2me | solution 1 for YMGlueballRatio.noncube_incidence_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:22:43.33641+00:00
-- url     : https://prove2.me/submissions/57d9d3ec-84e9-460b-81c3-5fafa3b30b25

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (k : Nat) (hk : k >= 1) (h : 3 * k <= k * (k - 1)) :
    k >= 4 := by
  match k with
  | 0 => omega
  | 1 => simp at h
  | 2 => simp at h
  | 3 => simp at h
  | n + 4 => omega
