-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_cauchy_interlacing_endpoint_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:55:18.966892+00:00
-- url     : https://prove2.me/submissions/3aa02bb6-3e56-46c4-8290-48cafe89e124

theorem solution (k lam mu x : Int) :
    4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
      = 4 * (x * x - (lam - mu) * x - (k - mu)) + (2 * k + lam - 4 * x) * mu := by
  grind
