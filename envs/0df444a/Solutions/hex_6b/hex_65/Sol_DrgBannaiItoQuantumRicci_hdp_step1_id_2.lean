-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.hdp_step1_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:31.623764+00:00
-- url     : https://prove2.me/submissions/99dbb12f-66b1-42a6-802c-ebe4a7645c55


theorem solution (q X : Int) :
    (2 * ((q * q + 1) * (q * q + q + 1)) - 4) * (q * ((q * q * X - 1) * (q * X - 1)))
      - ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      = ((q * q + 1) * (q * q + q + 1) - 2) * (q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X))) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
