-- Prove2me | solution 1 for QseriesFormalization.Ch10.toF4_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:47:51.720672+00:00
-- url     : https://prove2.me/submissions/ad5990c0-fd08-4b49-b781-a5d0af64e9ac

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x y : PhiInt) : toF4 (x * y) = f4mul (toF4 x) (toF4 y) := by
  ext
  · show (↑(x * y).a : ZMod 2) = ↑x.a * ↑y.a + ↑x.b * ↑y.b
    have : (x * y).a = x.a * y.a + x.b * y.b := rfl
    rw [this]; push_cast; ring
  · show (↑(x * y).b : ZMod 2) = ↑x.a * ↑y.b + ↑x.b * ↑y.a + ↑x.b * ↑y.b
    have : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
    rw [this]; push_cast; ring
end QseriesFormalization.Ch10
