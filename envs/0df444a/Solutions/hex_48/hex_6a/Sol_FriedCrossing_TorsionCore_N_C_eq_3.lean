-- Prove2me | solution 3 for FriedCrossing.TorsionCore.N_C_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:18.080247+00:00
-- url     : https://prove2.me/submissions/5715eab9-e47f-48d7-a7b3-954999fd44c6

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix
open FriedCrossing.TorsionCore
variable {K : Type*} [Field K]
theorem solution : (N_C : ℤ) = (1 * (1 + 1) + 2 * (2 - 1) + 1 * (1 + 1) + 0) / 2 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
