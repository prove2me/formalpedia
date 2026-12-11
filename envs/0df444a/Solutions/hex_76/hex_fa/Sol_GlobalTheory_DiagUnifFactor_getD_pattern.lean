-- Prove2me | solution 1 for GlobalTheory.DiagUnifFactor.getD_pattern
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:36:22.988936+00:00
-- url     : https://prove2.me/submissions/d64df059-41ce-4dfe-b6ea-d6b07d393b7a

import Mathlib
set_option autoImplicit false
theorem solution (k m i : ℕ) :
    (List.replicate k (1 : ℤ) ++ List.replicate m 0).getD i 0 = if i < k then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 <;> simp_all [List.getElem?_replicate] <;> split_ifs <;> simp
