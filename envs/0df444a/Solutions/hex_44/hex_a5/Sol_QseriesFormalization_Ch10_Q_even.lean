-- Prove2me | solution 1 for QseriesFormalization.Ch10.Q_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:19.404219+00:00
-- url     : https://prove2.me/submissions/f7b2a690-4e8c-4041-8772-0a959f71c6dd

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Theorems.hex_f8.hex_86.Thm_QseriesFormalization_Ch10_two_dvd_mul_succ

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k r : Int) : 2 ∣ Q k r := by
  unfold Q
  have h1 : 2 ∣ 2 * (2 * k ^ 2 + k + 3 * k * r) := dvd_mul_right 2 _
  have h2 : 2 ∣ r * (r + 1) := two_dvd_mul_succ r
  have hsum : 2 ∣ 2 * (2 * k ^ 2 + k + 3 * k * r) + r * (r + 1) := dvd_add h1 h2
  convert hsum using 1
  ring
end QseriesFormalization.Ch10
