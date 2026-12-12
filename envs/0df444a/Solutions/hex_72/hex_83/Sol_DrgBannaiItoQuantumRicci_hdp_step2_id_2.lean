-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.hdp_step2_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:28.568766+00:00
-- url     : https://prove2.me/submissions/dc0d38e6-8091-495e-a7f0-cdc187434671


theorem solution (q X : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      - (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X))
      = (((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * q * ((q + 1) * (q + 1) * (q + 1))) * (q * (X * X)) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
