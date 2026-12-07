-- Prove2me | solution 2 for FriedCrossing.TorsionCore.N_C_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:27.31876+00:00
-- url     : https://prove2.me/submissions/ac62d4e9-4671-4492-b1ff-015cae9b332a

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix
open FriedCrossing.TorsionCore
variable {K : Type*} [Field K]
theorem solution : (N_C : ℤ) = (1 * (1 + 1) + 2 * (2 - 1) + 1 * (1 + 1) + 0) / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
