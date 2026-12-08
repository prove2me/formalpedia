-- Prove2me | solution 2 for WorkbookSource.problem_3486
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.456484+00:00
-- url     : https://prove2.me/submissions/24974cb0-beb0-4b5c-91ce-d07306dcce22

import Mathlib
open Real Nat
theorem solution (N : ℕ) : 991 + 993 + 995 + 997 + 999 = 5000 - N → N = 25 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
