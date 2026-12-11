-- Prove2me | solution 1 for GlobalRatioMonotonicity.phi_sym_minus_hD_global_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:33:49.92091+00:00
-- url     : https://prove2.me/submissions/922c4b19-2fe0-4034-aa9e-d1abfe6d5bff

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (x y h : Rat) :
    -(1 + h * h / 3) ≤ x * x + y * y + x * y - 1 - h * (x + y) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - h), sq_nonneg (x+y), sq_nonneg (x+y-4*h/3), sq_nonneg (x+y-2*h/3)]
