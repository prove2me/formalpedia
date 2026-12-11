-- Prove2me | solution 2 for FiniteFreeAnticommutator.d4_O4_vs_U4_nonproportional_splitting
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:44:11.450562+00:00
-- url     : https://prove2.me/submissions/6294348e-0fa3-45a8-8704-5365b8d4e696

theorem solution :
    6 * (-10 : Int) = 5 * (-12) ∧
    6 * (10 : Int) = 5 * 12 ∧
    3 * (2 : Int) = 2 * 3 ∧
    6 * (2 : Int) ≠ 5 * 3 := by
  decide
