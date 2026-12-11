-- Prove2me | solution 1 for RectangularKroneckerSharp.m3_exact_residue_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:59:59.626416+00:00
-- url     : https://prove2.me/submissions/e7b4107e-4883-4c2f-b2ec-b74f9777f4f1

theorem solution :
    (8 + 1 : Nat) = 9 ∧
    9 * 648 = 5832 ∧
    8 * 729 = 5832 ∧
    24 * 243 = 5832 ∧
    27 * 48 = 2 * 648 := by
  decide
