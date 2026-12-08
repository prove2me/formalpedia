-- Prove2me | solution 2 for WorkbookSource.problem_34138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.223887+00:00
-- url     : https://prove2.me/submissions/62c10fa6-971e-4650-8103-d4f2c62443a7

import Mathlib
open Real Nat
theorem solution :
  (5^(2*1) ≡ 25 [ZMOD 100]) := by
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
