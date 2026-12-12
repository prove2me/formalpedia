-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.alt_poly_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:47.980053+00:00
-- url     : https://prove2.me/submissions/fdef9441-5a94-490e-b94a-6ea44c5f204b


theorem solution (q : Int) :
    (q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * ((q + 1) * (q + 1)) * (q * q - 1)
      = (q * q * q * q * q) * ((q - 2) * (2 * q + 3))
        + (q * q) * (3 * (q * q) * (q - 1) + q * (3 * (q * q) - 2) - 2) + 6 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
