-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.powNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:03.631227+00:00
-- url     : https://prove2.me/submissions/5eb3a328-b58a-4632-b15f-9d7c9cb3befb

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) (hq : 0 ≤ q) (n : Nat) : 0 ≤ q ^ n := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
