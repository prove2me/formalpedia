-- Prove2me | solution 1 for QuantumCoherenceGeometry.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:20:23.411138+00:00
-- url     : https://prove2.me/submissions/c2065f10-4f7b-4626-baf1-3c072ec70ae7

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Int.mul_pos ha hb
