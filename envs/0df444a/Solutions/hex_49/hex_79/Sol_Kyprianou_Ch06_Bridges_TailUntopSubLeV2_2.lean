-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailUntopSubLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:35.215484+00:00
-- url     : https://prove2.me/submissions/abc26b1b-a162-4618-bd4e-004dc244ef3b

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (l : WithTop NNReal) (s : NNReal) : l.untopD 0 - s ≤ l.untopD 0 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
