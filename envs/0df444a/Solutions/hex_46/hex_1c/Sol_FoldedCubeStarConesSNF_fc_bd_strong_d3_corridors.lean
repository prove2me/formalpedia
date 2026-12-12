-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_strong_d3_corridors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:21:47.66528+00:00
-- url     : https://prove2.me/submissions/63e26a64-e229-43e5-83df-4f649c5d843c

theorem solution (m : Nat) (hm : 2 ≤ m) :
    (1 * (23 * m - 36) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 2 * (23 * m - 36)) ∧
    (5 ≤ m → 5 * (7 * m - 12) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 6 * (7 * m - 12)) :=
  And.intro (And.intro (by omega) (by omega)) (fun hm5 => And.intro (by omega) (by omega))
