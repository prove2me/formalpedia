-- Prove2me | solution 1 for UnitaryMultFiniteFree.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:13:33.759563+00:00
-- url     : https://prove2.me/submissions/611f59e1-3e5d-4c67-b093-77d7f7ab146f

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
