-- Prove2me | solution 2 for WorkbookSource.problem_45871
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.916808+00:00
-- url     : https://prove2.me/submissions/e5531b11-689c-4c90-aa35-ac16856360f6

import Mathlib
open Real Nat
theorem solution : (101!)^100 > (100!)^101 := by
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
