-- Prove2me | solution 1 for KloostermanWignerMagic.k_wigner_cs_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:44:17.05219+00:00
-- url     : https://prove2.me/submissions/c7817115-ef7e-4698-83b8-6daf6c75206e

theorem solution (d k : Int) :
    k * k - d * d * k + d * k * (d * d - k) = k * (d - 1) * (d * d - k) := by
  grind
