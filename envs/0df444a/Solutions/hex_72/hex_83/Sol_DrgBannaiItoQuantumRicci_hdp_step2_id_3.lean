-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.hdp_step2_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:29:55.011735+00:00
-- url     : https://prove2.me/submissions/706c42de-bd7c-4fca-b542-e243bd4e2b70

theorem solution (q X : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      - (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X))
      = (((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * q * ((q + 1) * (q + 1) * (q + 1))) * (q * (X * X)) := by
  grind
