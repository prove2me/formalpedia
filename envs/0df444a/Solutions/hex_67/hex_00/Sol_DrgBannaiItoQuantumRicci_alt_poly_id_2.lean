-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.alt_poly_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:26:57.175966+00:00
-- url     : https://prove2.me/submissions/c5dbd7a9-89bc-417f-aace-75be735a5970

theorem solution (q : Int) :
    (q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * ((q + 1) * (q + 1)) * (q * q - 1)
      = (q * q * q * q * q) * ((q - 2) * (2 * q + 3))
        + (q * q) * (3 * (q * q) * (q - 1) + q * (3 * (q * q) - 2) - 2) + 6 := by
  grind
