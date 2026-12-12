-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.nonneg_prod3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:05:57.385165+00:00
-- url     : https://prove2.me/submissions/729ea11a-bb10-4974-b215-3fae4252484d

theorem solution {a b c : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) : a * b * c ≥ 0 :=
  Int.mul_nonneg (Int.mul_nonneg ha hb) hc
