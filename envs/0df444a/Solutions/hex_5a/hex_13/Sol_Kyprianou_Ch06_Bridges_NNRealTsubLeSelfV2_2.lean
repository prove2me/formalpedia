-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealTsubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:23.743765+00:00
-- url     : https://prove2.me/submissions/2e4777ec-6ca5-4930-9ef3-efbfa9296174

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a s : NNReal) : a - s <= a := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
