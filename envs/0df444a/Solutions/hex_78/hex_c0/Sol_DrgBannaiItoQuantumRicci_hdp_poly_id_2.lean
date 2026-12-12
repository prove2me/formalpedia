-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.hdp_poly_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:29:27.251839+00:00
-- url     : https://prove2.me/submissions/8a23b436-6d48-4a8e-900a-9c78f33f026e

theorem solution (q : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * q * ((q + 1) * (q + 1) * (q + 1))
      = q * q * q * (q * q * (2 * (q * q) + q + 1) - 4 * q - 6) - 6 * (q * q) - 3 * q + 3 := by
  grind
