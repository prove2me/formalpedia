-- Prove2me | solution 1 for QuantumSynapticPlasticity.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:47:00.640016+00:00
-- url     : https://prove2.me/submissions/5726a31f-8f69-46e0-8b9f-f84c6d1ae90e

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
