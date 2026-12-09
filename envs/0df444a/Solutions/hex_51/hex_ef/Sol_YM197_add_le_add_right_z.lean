-- Prove2me | solution 1 for YM197.add_le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:55:29.041144+00:00
-- url     : https://prove2.me/submissions/2adc7b6e-5f7b-465d-bef3-49763c84b517

theorem solution {a b : Nat} (h : a <= b) : (c : Nat) -> a + c <= b + c
  | 0 => h
  | Nat.succ c => Nat.succ_le_succ (solution h c)
