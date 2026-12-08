-- Prove2me | solution 1 for GraphProductCore.cone_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:42:41.400738+00:00
-- url     : https://prove2.me/submissions/c67871ea-09c1-4bde-965e-26ae9a4f10f4

theorem solution (m : Nat) :
    Nat.gcd 1 m = 1 :=
  Nat.gcd_one_left m
