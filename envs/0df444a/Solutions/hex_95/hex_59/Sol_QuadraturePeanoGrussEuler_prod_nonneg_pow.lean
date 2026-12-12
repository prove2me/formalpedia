-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.prod_nonneg_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:19:25.272617+00:00
-- url     : https://prove2.me/submissions/fc44b3e7-9deb-4e66-99ee-f34c6977a774

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_09.hex_32.Thm_QuadraturePeanoGrussEuler_pow_nonneg_int

open QuadraturePeanoGrussEuler

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Nat) :
    0 ≤ x ^ a * y ^ b :=
  Int.mul_nonneg (pow_nonneg_int x hx a) (pow_nonneg_int y hy b)
