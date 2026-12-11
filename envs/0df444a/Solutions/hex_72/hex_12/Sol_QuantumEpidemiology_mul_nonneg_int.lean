-- Prove2me | solution 1 for QuantumEpidemiology.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:21:26.148095+00:00
-- url     : https://prove2.me/submissions/3d39d3d1-da70-4966-8f6c-4bdec2d96923

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
