-- Prove2me | solution 2 for QuantumCoherenceGeometry.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:22:50.709987+00:00
-- url     : https://prove2.me/submissions/5949613a-f56c-47a8-822c-593628d1fede

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
