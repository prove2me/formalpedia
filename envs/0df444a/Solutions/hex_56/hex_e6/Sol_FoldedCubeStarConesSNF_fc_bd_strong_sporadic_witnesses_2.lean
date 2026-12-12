-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_bd_strong_sporadic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:21:31.075911+00:00
-- url     : https://prove2.me/submissions/2d6f69b8-350b-4439-a930-f62f7822af45

theorem solution :
    (3 * (13 * 2 - 20) = 9 * (7 * 2 - 12)) ∧
    (3 * (13 * 4 - 20) = 6 * (7 * 4 - 12)) ∧
    (3 * (13 * 3 - 20) % (7 * 3 - 12) ≠ 0) := by decide
