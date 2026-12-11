-- Prove2me | solution 2 for QuantumEpigenetics.T29_yamanaka_threshold_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:06:11.707746+00:00
-- url     : https://prove2.me/submissions/5bb9bb8d-beee-4d84-98e7-80d74e8d7d9a

theorem solution (d kappa delta : Int)
    (hwin : 4 * (d - 1) * delta < d * kappa) :
    0 < d * kappa - 4 * (d - 1) * delta := by
  omega
