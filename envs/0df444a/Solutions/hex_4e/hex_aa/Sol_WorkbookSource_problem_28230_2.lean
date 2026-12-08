-- Prove2me | solution 2 for WorkbookSource.problem_28230
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.469114+00:00
-- url     : https://prove2.me/submissions/4a64ffa9-7334-4b46-824c-44ab0cc1b58f

import Mathlib
open Real Nat
theorem solution : (1684 : ℚ) / 405 > 13845 / 3344 := by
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
