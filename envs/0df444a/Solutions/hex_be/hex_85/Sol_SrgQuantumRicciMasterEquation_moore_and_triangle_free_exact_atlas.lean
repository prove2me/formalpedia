-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.moore_and_triangle_free_exact_atlas
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:56:20.679564+00:00
-- url     : https://prove2.me/submissions/ce1f8a52-5a4d-4ed5-ab73-7f04169531d5

theorem solution :
    -- mu = 1: 4*kappa = 4 - 2k
    (4 - 2 * 2 = 0 ∧ 4 - 2 * 3 = -2 ∧ 4 - 2 * 7 = -10 ∧ 4 - 2 * 57 = -110) ∧
    -- mu >= 2: parabola margin (2k*mu - 4k + 4*mu)*v - 4*mu > 0 for Clebsch, Gewirtz, M22, Higman-Sims
    ((2 * 5 * 2 - 4 * 5 + 4 * 2) * 16 > 4 * 2 ∧
     (2 * 10 * 2 - 4 * 10 + 4 * 2) * 56 > 4 * 2 ∧
     (2 * 16 * 4 - 4 * 16 + 4 * 4) * 77 > 4 * 4 ∧
     (2 * 22 * 6 - 4 * 22 + 4 * 6) * 100 > 4 * 6) := by
  decide
