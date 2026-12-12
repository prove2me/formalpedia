-- Prove2me | solution 1 for CovariantQECGeometry.binom_absorption
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:52:26.894723+00:00
-- url     : https://prove2.me/submissions/3a5faefd-4d97-4b1a-b4ae-d0e11e8d60d2

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution :
    ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
      have ih := solution n 0
      simp [binom] at ih ⊢
      omega
  | n + 1, k + 1 => by
      have ih1 := solution n k
      have ih2 := solution n (k + 1)
      simp [binom] at ih1 ih2 ⊢
      grind
