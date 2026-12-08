-- Prove2me | solution 2 for WorkbookSource.problem_55362
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.456684+00:00
-- url     : https://prove2.me/submissions/b4f21858-faf5-453a-b29a-7d469a299ad2

import Mathlib
open Real Nat
theorem solution : 5 * (137 + 137) ^ 2 + 137 * 137 ≡ 0 [ZMOD 411] := by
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
