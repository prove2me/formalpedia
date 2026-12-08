-- Prove2me | solution 3 for QseriesFormalization.Ch10.PhiInt.norm_epsInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:14.688315+00:00
-- url     : https://prove2.me/submissions/38889bc5-bda2-4841-849f-06505b14d26c

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
theorem solution : norm epsInv = 1 := by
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
  | (try unfold norm; try unfold epsInv; first | rfl | ring | abel | norm_num | simp_all | grind)
