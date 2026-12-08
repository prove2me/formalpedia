-- Prove2me | solution 2 for WorkbookSource.problem_56488
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.892412+00:00
-- url     : https://prove2.me/submissions/bd61b0ed-8ce5-4dd1-9f78-d365f0b07481

import Mathlib
open Real Nat
theorem solution : (50^100) > 100! := by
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
