-- Prove2me | solution 1 for O3.thetaZeroStep_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:14.818595+00:00
-- url     : https://prove2.me/submissions/8c6e7dcf-bed3-425b-ba8e-0046bfaa98b2

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (t : ℝ) : (1 : ℝ) / 2 < thetaZeroStep t := by
  unfold thetaZeroStep
  have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + 8 * t ^ 2)
  linarith
end O3
