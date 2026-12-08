-- Prove2me | solution 2 for WorkbookSyntax.plus_42290
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:32:22.262726+00:00
-- url     : https://prove2.me/submissions/95152edb-d418-489e-adcb-b5d8d7caab27

import Mathlib
open Nat
theorem solution :
  ∑ k ∈ (Finset.range 20), (2^k) % 25 = 250 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Finset.range; first | rfl | ring | abel | norm_num | simp_all | grind)
