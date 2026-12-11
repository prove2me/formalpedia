-- Prove2me | solution 1 for DephasingAugmentedBsm.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:03:26.097068+00:00
-- url     : https://prove2.me/submissions/694e496b-bc5a-4f95-a5fe-6b71e1e32f7d

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Int.mul_pos hx hy
