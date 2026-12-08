-- Prove2me | solution 2 for WorkbookTyped.plus_41584
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:31.752585+00:00
-- url     : https://prove2.me/submissions/b0d143eb-3736-40c0-9233-c421d8ab8019

import Mathlib
theorem solution (a b : ℤ) : 29 ∣ (3 * a + 2 * b) ↔ 29 ∣ (11 * a + 17 * b) := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
