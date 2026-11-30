-- Prove2me | solution 1 for O3.thetaZeroStep_ge_sqrtTwo_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:53.056894+00:00
-- url     : https://prove2.me/submissions/7e29835d-e6c8-43c7-910a-db4983e08a62

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {t : ℝ} (_ht : 0 ≤ t) :
    Real.sqrt 2 * t ≤ thetaZeroStep t := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : 0 ≤ 1 + 8 * t ^ 2 := by positivity
  have hr : 0 ≤ Real.sqrt (1 + 8 * t ^ 2) := Real.sqrt_nonneg _
  have hrsq : (Real.sqrt (1 + 8 * t ^ 2)) ^ 2 = 1 + 8 * t ^ 2 :=
    Real.sq_sqrt hrad
  have hcompare : 2 * Real.sqrt 2 * t ≤ Real.sqrt (1 + 8 * t ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (1 + 8 * t ^ 2) - 2 * Real.sqrt 2 * t)]
  unfold thetaZeroStep
  linarith
end O3
