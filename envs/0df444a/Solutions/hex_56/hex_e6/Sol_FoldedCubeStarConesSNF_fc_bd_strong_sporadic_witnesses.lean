-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_strong_sporadic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:20:16.362416+00:00
-- url     : https://prove2.me/submissions/46358a4f-b7bc-4e30-9007-ed62f1469f06

theorem solution :
    (3 * (13 * 2 - 20) = 9 * (7 * 2 - 12)) ∧
    (3 * (13 * 4 - 20) = 6 * (7 * 4 - 12)) ∧
    (3 * (13 * 3 - 20) % (7 * 3 - 12) ≠ 0) := by decide
