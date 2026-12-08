-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalExpPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.440484+00:00
-- url     : https://prove2.me/submissions/166f0be4-f499-4dca-b61b-9d79978bbacf

import Mathlib
set_option autoImplicit false
theorem solution
    (q s : Real) : 0 < Real.exp (-q * s) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
