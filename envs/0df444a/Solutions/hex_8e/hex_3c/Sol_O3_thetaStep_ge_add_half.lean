-- Prove2me | solution 1 for O3.thetaStep_ge_add_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:49.513807+00:00
-- url     : https://prove2.me/submissions/eebda2f4-5f8e-4ba5-ae91-81f406ff9864

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {t : ℝ} (ht : 0 ≤ t) :
    t + 1 / 2 ≤ thetaStep t := by
  have hrad : 0 ≤ 1 + 4 * t ^ 2 := by positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_nonneg _
  have hsqrt_sq := Real.sq_sqrt hrad
  have hsqrt_ge : 2 * t ≤ Real.sqrt (1 + 4 * t ^ 2) := by nlinarith
  unfold thetaStep
  linarith
end O3
