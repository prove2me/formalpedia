-- Prove2me | solution 1 for Airr_8BJV10.multifrey_36a1_level864_rat_x1m4_q7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:36:08.66638+00:00
-- url     : https://prove2.me/submissions/cfb19db1-dfd4-4d4d-9d5b-0b2b59994170

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    ∀ x y : Fin 7, (x.val ^ 3 + y.val ^ 6) % 7 ≠ 0 →
      let B := (y.val * y.val) % 7
      let A := (y.val ^ 3) % 7
      let t1 := ellTrace 7 ((3 * x.val * B) % 7) ((7 + x.val ^ 3 % 7 - B ^ 3 % 7) % 7)
      let t2 := ellTrace 7 ((3 * x.val) % 7) ((2 * A) % 7)
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - (-3)).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - (-1)).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - 1).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - 3).natAbs) = true := by
  decide
