-- Prove2me | solution 1 for YM190.le_refl_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:50:03.840996+00:00
-- url     : https://prove2.me/submissions/ea340088-55c5-4c66-923f-e505945cb562

theorem solution (a : Nat) : a ≤ a := Nat.le.refl
