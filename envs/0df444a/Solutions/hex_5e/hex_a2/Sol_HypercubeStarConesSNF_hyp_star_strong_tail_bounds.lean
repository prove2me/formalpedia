-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_strong_tail_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:23:22.526996+00:00
-- url     : https://prove2.me/submissions/006837c6-3ef2-4b79-afb7-f2e149d9f892

theorem solution (m : Nat) :
    (3 ≤ m → 5 < 8 * m - 15 ∧ (32 * m - 55) = 4 * (8 * m - 15) + 5) ∧
    (5 ≤ m → m < 3 * m - 8 ∧ (14 * m - 32) = 2 * (6 * m - 16) + 2 * m) := by
  exact ⟨fun hm => ⟨by omega, by omega⟩, fun hm => ⟨by omega, by omega⟩⟩
