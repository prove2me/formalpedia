-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.nonneg_prod4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:24.629594+00:00
-- url     : https://prove2.me/submissions/896ef3c2-b5f5-4179-b94b-8a397a8ea884


theorem solution {a b c d : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) :
    a * b * c * d ≥ 0 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
