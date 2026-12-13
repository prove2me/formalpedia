-- Prove2me | solution 2 for SZ.greedy_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:59.397297+00:00
-- url     : https://prove2.me/submissions/c9445ceb-a75d-4bd9-81dd-2c34c56adec3

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Field.Basic
import Definitions.hex_9e.hex_07.Def_SZ_Tijdeman
set_option autoImplicit false
open SZ
variable {α : ℝ}
theorem solution (α : ℝ) : greedy α 0 = 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold greedy; first | rfl | simp_all | ring | omega | grind | aesop)
