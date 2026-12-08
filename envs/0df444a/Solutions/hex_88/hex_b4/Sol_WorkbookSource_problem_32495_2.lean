-- Prove2me | solution 2 for WorkbookSource.problem_32495
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.151372+00:00
-- url     : https://prove2.me/submissions/4fb66272-44a7-4a66-b334-d510e97336f7

import Mathlib
open Real Nat
theorem solution : 123 ≡ (1 + 2 + 3) [ZMOD 9] := by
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
