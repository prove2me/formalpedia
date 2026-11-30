-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.fact1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:37:45.648154+00:00
-- url     : https://prove2.me/submissions/2d266d9f-dd30-49b2-af34-44c08603549b

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable (m : ℕ)
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
namespace PositivityTheory.HtPt.Kftwo
theorem _root_.solution (hm : 0 < m) : ∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r := fun r h => by
  have : (1 : ℚ) ≤ m := by exact_mod_cast hm
  nlinarith [sq_nonneg (r - 1 / 2)]
end PositivityTheory.HtPt.Kftwo
