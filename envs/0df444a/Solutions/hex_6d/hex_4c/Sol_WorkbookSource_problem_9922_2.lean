-- Prove2me | solution 2 for WorkbookSource.problem_9922
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:53.075649+00:00
-- url     : https://prove2.me/submissions/4f186d35-9709-46c2-a09e-c01456dec11f

import Mathlib
open Real Nat
theorem solution (a b c d e f : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) : a + b + c + d + e + f ≥ 6 := by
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
