-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.hdp_step1_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:29:38.55673+00:00
-- url     : https://prove2.me/submissions/85ae09d1-1935-4552-bd44-9327779f9245

theorem solution (q X : Int) :
    (2 * ((q * q + 1) * (q * q + q + 1)) - 4) * (q * ((q * q * X - 1) * (q * X - 1)))
      - ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      = ((q * q + 1) * (q * q + q + 1) - 2) * (q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X))) := by
  grind
