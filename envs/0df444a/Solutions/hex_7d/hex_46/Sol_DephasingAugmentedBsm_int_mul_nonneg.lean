-- Prove2me | solution 1 for DephasingAugmentedBsm.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:03:37.59588+00:00
-- url     : https://prove2.me/submissions/7091950f-f140-4cd4-8f87-88f93fe9cad6

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Int.mul_nonneg hx hy
