-- Prove2me | solution 1 for QuantumThermomajorization.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:25:19.539653+00:00
-- url     : https://prove2.me/submissions/3877013c-21dd-4cbd-a461-b9c81a37b98a

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
