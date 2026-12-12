-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.nonneg_prod2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:05:40.818772+00:00
-- url     : https://prove2.me/submissions/a279361d-29fb-44c5-9597-c59d7d70d058

theorem solution {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 :=
  Int.mul_nonneg ha hb
