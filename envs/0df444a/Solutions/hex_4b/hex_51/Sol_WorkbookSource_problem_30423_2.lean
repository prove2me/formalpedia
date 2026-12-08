-- Prove2me | solution 2 for WorkbookSource.problem_30423
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:23.694382+00:00
-- url     : https://prove2.me/submissions/47d7f4c5-4e3f-40be-8069-05781996a497

import Mathlib
open Real Nat
theorem solution (x : ℕ) (hx : x < 24) : ¬ (x % 3 = 0 ∧ x % 8 = 0 ∧ x % 4 ≠ 0) := by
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
