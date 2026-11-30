-- Prove2me | solution 1 for QseriesFormalization.Ch10.discreteLog_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:56.185132+00:00
-- url     : https://prove2.me/submissions/bc5a5048-596b-4791-a6d9-e50e93708baa

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Theorems.hex_66.hex_fa.Thm_QseriesFormalization_Ch10_toF4_mul
import Theorems.hex_d3.hex_73.Thm_QseriesFormalization_Ch10_discreteLog_f4mul

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x y : PhiInt)
    (hx : toF4 x ≠ (0, 0)) (hy : toF4 y ≠ (0, 0)) :
    discreteLog (toF4 (x * y)) = discreteLog (toF4 x) + discreteLog (toF4 y) := by
  rw [toF4_mul, discreteLog_f4mul _ _ hx hy]
end QseriesFormalization.Ch10
