-- Prove2me | solution 1 for O3.thetaStep_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:40.366747+00:00
-- url     : https://prove2.me/submissions/aa2608e3-752a-4caa-ba97-04d1e2971479

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (t : ℝ) :
    (thetaStep t) ^ 2 - thetaStep t = t ^ 2 := by
  have hrad : 0 ≤ 1 + 4 * t ^ 2 := by positivity
  have hsqrt := Real.sq_sqrt hrad
  unfold thetaStep
  nlinarith
end O3
