-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.hdp_poly_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:34.72082+00:00
-- url     : https://prove2.me/submissions/5fb26cc0-21ba-47e7-8c20-77363ea49ab1


theorem solution (q : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * q * ((q + 1) * (q + 1) * (q + 1))
      = q * q * q * (q * q * (2 * (q * q) + q + 1) - 4 * q - 6) - 6 * (q * q) - 3 * q + 3 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
