-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.nonneg_prod2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:59:00.069638+00:00
-- url     : https://prove2.me/submissions/ef9f5727-ea77-45ab-b21e-0bb0163e304b


theorem solution {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
