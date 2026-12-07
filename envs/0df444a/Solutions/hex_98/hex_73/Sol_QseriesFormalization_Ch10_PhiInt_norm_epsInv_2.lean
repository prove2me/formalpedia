-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.norm_epsInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.97706+00:00
-- url     : https://prove2.me/submissions/56116a3e-7909-4c7b-b937-f65dbf1e5132

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
theorem solution : norm epsInv = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
