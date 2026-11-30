-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:01:39.409246+00:00
-- url     : https://prove2.me/submissions/d7f34948-df8c-40fc-a31a-709f23abe1f2

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Theorems.hex_c5.hex_5f.Thm_QseriesFormalization_Ch10_toF4_star_as_frobenius
import Theorems.hex_f9.hex_fc.Thm_QseriesFormalization_Ch10_discreteLog_star_eq_double


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf (PhiInt.star x) = 2 * lambdaOf x := by
  unfold lambdaOf
  rw [toF4_star_as_frobenius]
  exact discreteLog_star_eq_double (toF4 x) hx
end QseriesFormalization.Ch10
