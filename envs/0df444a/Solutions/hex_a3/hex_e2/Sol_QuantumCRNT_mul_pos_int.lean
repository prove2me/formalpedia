-- Prove2me | solution 1 for QuantumCRNT.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:34:55.302732+00:00
-- url     : https://prove2.me/submissions/05217fa8-fb61-48f9-86e6-98a3b1cc705c

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
