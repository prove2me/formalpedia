-- Prove2me | solution 1 for C89cBilinearRefinement.thm_bipartite_eulerian_sizes_K6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:31:38.942185+00:00
-- url     : https://prove2.me/submissions/29121fe9-697d-4dc6-a840-09eb7051797d

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution
    (k : Nat)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (he0 : d0 % 2 = 0) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (he3 : d3 % 2 = 0) (he4 : d4 % 2 = 0) (he5 : d5 % 2 = 0)
    -- Every vertex on the k-side has degree <= 6 - k, and on the (6-k)-side has degree <= k;
    -- total edges m = sum on left = sum on right.
    (m : Nat)
    (h_split :
      (k = 0 ∧ m = 0) ∨
      (k = 1 ∧ m = d0 ∧ d0 ≤ 5 ∧ m = d1 + d2 + d3 + d4 + d5 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ d5 ≤ 1) ∨
      (k = 2 ∧ m = d0 + d1 ∧ d0 ≤ 4 ∧ d1 ≤ 4 ∧ m = d2 + d3 + d4 + d5 ∧ d2 ≤ 2 ∧ d3 ≤ 2 ∧ d4 ≤ 2 ∧ d5 ≤ 2) ∨
      (k = 3 ∧ m = d0 + d1 + d2 ∧ d0 ≤ 3 ∧ d1 ≤ 3 ∧ d2 ≤ 3 ∧ m = d3 + d4 + d5 ∧ d3 ≤ 3 ∧ d4 ≤ 3 ∧ d5 ≤ 3) ∨
      (k = 4 ∧ m = d0 + d1 + d2 + d3 ∧ d0 ≤ 2 ∧ d1 ≤ 2 ∧ d2 ≤ 2 ∧ d3 ≤ 2 ∧ m = d4 + d5 ∧ d4 ≤ 4 ∧ d5 ≤ 4) ∨
      (k = 5 ∧ m = d0 + d1 + d2 + d3 + d4 ∧ d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ m = d5 ∧ d5 ≤ 5) ∨
      (k = 6 ∧ m = 0))
    -- Simple bipartite graph: no 2-edge Eulerian subgraph exists (if a vertex on one side has deg 2,
    -- its 2 distinct neighbors on the other side each have even degree >= 2, so m >= 4!)
    (h_simple : m ≠ 2) :
    m = 0 ∨ m = 4 ∨ m = 6 ∨ m = 8 := by
  omega
