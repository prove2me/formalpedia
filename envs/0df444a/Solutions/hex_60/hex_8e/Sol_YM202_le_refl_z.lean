-- Prove2me | solution 1 for YM202.le_refl_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:27:06.308175+00:00
-- url     : https://prove2.me/submissions/2a6d691a-b325-44cc-86f3-25899887364c

theorem solution (a : Nat) : a <= a := Nat.le.refl
