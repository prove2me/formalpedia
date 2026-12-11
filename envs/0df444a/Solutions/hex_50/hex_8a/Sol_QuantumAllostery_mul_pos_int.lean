-- Prove2me | solution 1 for QuantumAllostery.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:12:45.579075+00:00
-- url     : https://prove2.me/submissions/9e26fbe0-3a13-435b-90da-93c7a6b6f2ea

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
