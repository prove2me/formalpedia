-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.alt_step2_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:27:24.924407+00:00
-- url     : https://prove2.me/submissions/7cca0d2f-bd7b-418c-923c-2c470cac85a8

theorem solution (q X : Int) :
    (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      - (q * (q + 1) * X) * (q * (q + 1) * X) * (q * q - 1)
      = ((q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * ((q + 1) * (q + 1)) * (q * q - 1)) * (X * X) := by
  grind
