-- Prove2me | solution 2 for Csg.CSG.bwInd_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:37.115342+00:00
-- url     : https://prove2.me/submissions/54f8cafb-7789-4d5e-ac7a-f66c1a829ec6

import Mathlib
import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Definitions.hex_b1.hex_aa.Def_Csg_BackwardInduction
set_option autoImplicit true
open Csg
open Csg.CSG
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
variable (C : CSG S A1 A2)
theorem solution (rFin : S → ℝ) : C.bwInd rFin 0 = rFin := by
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
  | (try unfold C.bwInd; try unfold rFin; first | rfl | simp_all | ring | omega | grind | aesop)
