-- Prove2me | solution 2 for WorkbookSource.problem_53578
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.539144+00:00
-- url     : https://prove2.me/submissions/74854d48-2290-4771-bd0e-b30728b24dcd

import Mathlib
open Real Nat
theorem solution : (2014 * 2015 * 4029) / 6 + (3 * 2014 * 2015) / 2 ≡ 5330 [MOD 10^4] := by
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
