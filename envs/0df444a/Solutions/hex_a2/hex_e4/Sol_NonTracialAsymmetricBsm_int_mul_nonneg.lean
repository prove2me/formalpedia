-- Prove2me | solution 1 for NonTracialAsymmetricBsm.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:17:50.409018+00:00
-- url     : https://prove2.me/submissions/515f5a98-12d5-4b99-8d03-85318014e792

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Int.mul_nonneg hx hy
