-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_dual_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:19:37.933793+00:00
-- url     : https://prove2.me/submissions/4416b6d3-05a4-4df3-8866-2c7c3173ce8c

theorem solution (w1 w2 c1 c2 : Nat) :
    ((w1 + w2) % 2 = 1 → c1 = c2 → (w1 + c1) % 2 ≠ (w2 + c2) % 2) ∧
    ((w1 + w2) % 2 = 1 → (c1 + c2) % 2 = 1 → w1 % 2 ≠ w2 % 2) := by
  constructor
  · intro hw hc; omega
  · intro hw _; omega
