-- Prove2me | solution 1 for QuantumEpidemiology.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:21:37.555222+00:00
-- url     : https://prove2.me/submissions/607f6261-70f2-4aee-b96b-5f2ef2255bac

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
