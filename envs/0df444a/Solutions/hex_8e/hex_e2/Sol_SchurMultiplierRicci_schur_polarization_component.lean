-- Prove2me | solution 1 for SchurMultiplierRicci.schur_polarization_component
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:03:28.574561+00:00
-- url     : https://prove2.me/submissions/c2c8521e-8d2b-461f-a449-4b78de02c275

theorem solution (x y : Int) :
    x * x + y * y - (x - y) * (x - y) = 2 * (x * y) := by
  grind
