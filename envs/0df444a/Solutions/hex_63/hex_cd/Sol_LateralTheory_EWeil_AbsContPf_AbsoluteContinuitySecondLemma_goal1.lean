-- Prove2me | solution 1 for LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:44.659222+00:00
-- url     : https://prove2.me/submissions/8b6011d9-562c-49ab-b556-95a8f1793001

import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
import Definitions.hex_e7.hex_4a.Def_Development_EtaleCohomology_WeilConjectures_AbsContPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsContPf
universe u v
open LateralTheory.EWeil.ContinCut
open LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma
namespace LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma
theorem _root_.solution (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (q : ℚ_[l]) : ‖a • q‖ = ‖a‖ * ‖q‖ := by
  rw [Algebra.smul_def, norm_mul]; rfl
end LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma
