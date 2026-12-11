-- Prove2me | solution 1 for QuantumCloningEstimation.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:11:55.134503+00:00
-- url     : https://prove2.me/submissions/3a7478c2-500e-4242-a98e-4c671246ddb7

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
