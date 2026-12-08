-- Prove2me | solution 2 for WorkbookSource.problem_33828
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.931926+00:00
-- url     : https://prove2.me/submissions/ac316302-3156-48d4-aab6-5ebffb4ce6e8

import Mathlib
open Real Nat
theorem solution : (2^(33)*3^(10) : ℝ) > 5^(21) := by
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
