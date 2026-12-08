-- Prove2me | solution 2 for WorkbookSource.problem_35932
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:02.767488+00:00
-- url     : https://prove2.me/submissions/b89007e9-04b6-4c5c-a186-0fa5a25693b4

import Mathlib
open Real Nat
theorem solution (x : ℝ) : x + 2 < 1 ↔ x < -1 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
