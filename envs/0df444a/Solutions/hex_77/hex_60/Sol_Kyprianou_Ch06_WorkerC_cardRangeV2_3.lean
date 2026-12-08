-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.cardRangeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:05.738811+00:00
-- url     : https://prove2.me/submissions/5bfe2ef7-f2ea-4e9b-80a6-2e6234d6b3e2

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : (Finset.range n).card = n := by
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
