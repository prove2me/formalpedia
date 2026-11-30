-- Prove2me | solution 1 for QseriesFormalization.Ch10.two_mul_triZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:07:48.881771+00:00
-- url     : https://prove2.me/submissions/0ba1444a-a454-4b9d-a579-52efc0397a0a

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Theorems.hex_f8.hex_86.Thm_QseriesFormalization_Ch10_two_dvd_mul_succ

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (r : Int) : 2 * triZ r = r * (r + 1) := by
  unfold triZ
  exact Int.mul_ediv_cancel' (two_dvd_mul_succ r)
end QseriesFormalization.Ch10
