-- Prove2me | solution 1 for QuantumDivergenceSynchronization.mul_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:40:43.142917+00:00
-- url     : https://prove2.me/submissions/f6e63093-7c3a-46c4-85e5-bc4ff0e52d12

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
