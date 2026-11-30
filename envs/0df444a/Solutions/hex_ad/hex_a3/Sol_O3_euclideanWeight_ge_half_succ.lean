-- Prove2me | solution 1 for O3.euclideanWeight_ge_half_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:54.647716+00:00
-- url     : https://prove2.me/submissions/b820b1a6-f48e-4d1c-8807-493e39f90516

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {k : ℕ}
    (hA : ((k : ℝ) + 1) ^ 2 / 4 ≤ euclideanA k) :
    ((k : ℝ) + 2) / 2 ≤ euclideanWeight (euclideanA k) := by
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hrad : 0 ≤ 1 + 4 * euclideanA k := by
    have := euclideanA_nonneg k
    linarith
  have hsqrt_sq := Real.sq_sqrt hrad
  have hsqrt_nonneg := Real.sqrt_nonneg (1 + 4 * euclideanA k)
  have htarget_nonneg : 0 ≤ (k : ℝ) + 1 := by positivity
  have hsqrt_ge : (k : ℝ) + 1 ≤ Real.sqrt (1 + 4 * euclideanA k) := by
    nlinarith
  unfold euclideanWeight
  linarith
end O3
