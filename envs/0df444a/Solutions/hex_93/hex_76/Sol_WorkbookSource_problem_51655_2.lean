-- Prove2me | solution 2 for WorkbookSource.problem_51655
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:52.114897+00:00
-- url     : https://prove2.me/submissions/6ade736d-9d83-4d07-b28e-e35e15518f12

import Mathlib
open Real Nat
theorem solution (h₁ : 2 ∣ 2310) (h₂ : 3 ∣ 2310) (h₃ : 5 ∣ 2310) (h₄ : 7 ∣ 2310) (h₅ : 11 ∣ 2310) : 2310 = 2*3*5*7*11 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
