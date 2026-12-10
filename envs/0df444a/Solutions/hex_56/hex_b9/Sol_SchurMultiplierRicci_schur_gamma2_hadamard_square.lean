-- Prove2me | solution 1 for SchurMultiplierRicci.schur_gamma2_hadamard_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:03:45.241591+00:00
-- url     : https://prove2.me/submissions/d00ffc78-67e5-4362-88bf-9f82da7cdfce

theorem solution (A_ij A_il A_jl G_jl : Int)
    (hpol : A_ij + A_il - A_jl = 2 * G_jl) :
    (A_ij + A_il - A_jl) * (A_ij + A_il - A_jl) = 4 * (G_jl * G_jl) := by
  grind
