-- Prove2me | solution 1 for QuantumMorphogenesis.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:17:19.286199+00:00
-- url     : https://prove2.me/submissions/dcf02100-3c94-4333-9084-cc539f383192

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
