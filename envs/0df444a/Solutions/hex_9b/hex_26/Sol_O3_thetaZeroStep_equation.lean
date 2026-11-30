-- Prove2me | solution 1 for O3.thetaZeroStep_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:43.673451+00:00
-- url     : https://prove2.me/submissions/3dae1219-fbe8-4a2f-8213-83d3886fab9e

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (t : ℝ) :
    (thetaZeroStep t) ^ 2 - thetaZeroStep t = 2 * t ^ 2 := by
  have hrad : 0 ≤ 1 + 8 * t ^ 2 := by positivity
  have hsqrt := Real.sq_sqrt hrad
  unfold thetaZeroStep
  nlinarith
end O3
