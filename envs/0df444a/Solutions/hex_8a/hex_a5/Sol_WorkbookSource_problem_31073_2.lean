-- Prove2me | solution 2 for WorkbookSource.problem_31073
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:02.821028+00:00
-- url     : https://prove2.me/submissions/579169d9-8e2d-4b37-9dc8-dea2eab9ccf7

import Mathlib
open Real Nat
theorem solution (n : ℝ) : n + 2 = n / 2 ↔ n = -4 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
