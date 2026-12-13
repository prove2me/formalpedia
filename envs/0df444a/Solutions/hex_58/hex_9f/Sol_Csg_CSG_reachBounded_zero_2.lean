-- Prove2me | solution 2 for Csg.CSG.reachBounded_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:57.402957+00:00
-- url     : https://prove2.me/submissions/75fb102d-c76d-4f82-8eb3-6195dea511f3

import Mathlib
import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
set_option autoImplicit true
open Csg
open Csg.CSG
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
variable (C : CSG S A1 A2)
theorem solution (goal : S → Prop) [DecidablePred goal] (s : S) :
    C.reachBounded goal 0 s = if goal s then 1 else 0 := by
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
  | (try unfold C.reachBounded; try unfold goal; first | rfl | simp_all | ring | omega | grind | aesop)
