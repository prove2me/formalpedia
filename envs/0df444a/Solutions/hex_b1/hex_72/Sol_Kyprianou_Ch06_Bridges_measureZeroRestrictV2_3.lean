-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureZeroRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:07.492025+00:00
-- url     : https://prove2.me/submissions/14966522-40f7-4cec-9408-e6e997a1371d

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (s : Set α) :
    (0 : Measure α).restrict s = 0 := by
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
