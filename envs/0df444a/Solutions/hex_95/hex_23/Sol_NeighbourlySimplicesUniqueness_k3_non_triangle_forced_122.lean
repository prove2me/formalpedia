-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k3_non_triangle_forced_122
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:34:33.26502+00:00
-- url     : https://prove2.me/submissions/d3b1b7c4-cb78-44e2-b041-cf551d75326f

theorem solution (c1 c2 c3 : Nat)
    (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (hex : c1 + c2 ≥ 3) (hsum : c1 + c2 + c3 = 5) :
    c1 = 1 ∧ c2 = 2 ∧ c3 = 2 :=
  ⟨by omega, by omega, by omega⟩
