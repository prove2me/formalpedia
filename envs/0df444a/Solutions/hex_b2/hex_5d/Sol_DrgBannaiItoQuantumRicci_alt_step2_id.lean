-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.alt_step2_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:42.916822+00:00
-- url     : https://prove2.me/submissions/606369ee-bc06-4220-be23-8cccd583217c


theorem solution (q X : Int) :
    (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      - (q * (q + 1) * X) * (q * (q + 1) * X) * (q * q - 1)
      = ((q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * ((q + 1) * (q + 1)) * (q * q - 1)) * (X * X) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
