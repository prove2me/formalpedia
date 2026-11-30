-- Prove2me | solution 1 for LateralTheory.E.BaseLocLocPf.BaseLocLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:16.335298+00:00
-- url     : https://prove2.me/submissions/b1227a80-d16c-4ef6-b245-d7d45642c111

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_4b.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_BaseLocLocPf
import Theorems.hex_5c.hex_4a.Thm_LateralTheory_E_BaseLocLocPf_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.BaseLocLocPf
namespace LateralTheory.E.BaseLocLocPf
theorem _root_.solution : LateralTheory.E.BaseAICPf.BaseLocLoc := by
  intro Z S c _ _ _ _ _ x W y hy
  exact chart c x W y hy
end LateralTheory.E.BaseLocLocPf
