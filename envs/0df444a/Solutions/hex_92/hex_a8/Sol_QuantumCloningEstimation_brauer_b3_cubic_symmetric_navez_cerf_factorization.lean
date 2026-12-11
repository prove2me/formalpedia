-- Prove2me | solution 1 for QuantumCloningEstimation.brauer_b3_cubic_symmetric_navez_cerf_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:15:16.568086+00:00
-- url     : https://prove2.me/submissions/d15939a1-ef77-4a7b-bb91-a4fdf5b9acc8

theorem solution (d lam w : Int) :
    lam * lam * lam - (d + 1) * (w + w) * lam * lam
      + ((d * d + 2 * d - 2) * w * w - (w * w + w * w)) * lam
      + (w + w) * ((d + 1) * (w * w + w * w) - 2 * w * w)
    = (lam - d * w) * (lam * lam - (d + 2) * w * lam - 4 * w * w) := by
  grind
