-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.nonneg_prod3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:57.77532+00:00
-- url     : https://prove2.me/submissions/e5697f22-acae-46aa-9cb0-2a1165fcfb41


theorem solution {a b c : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) : a * b * c ≥ 0 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
