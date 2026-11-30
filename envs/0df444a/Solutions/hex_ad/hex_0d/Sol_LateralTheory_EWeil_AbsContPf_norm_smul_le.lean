-- Prove2me | solution 1 for LateralTheory.EWeil.AbsContPf.norm_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:26.763873+00:00
-- url     : https://prove2.me/submissions/681c401e-7acb-4d05-8d93-1f4c50c6ed34

import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
import Definitions.hex_e7.hex_4a.Def_Development_EtaleCohomology_WeilConjectures_AbsContPf
import Theorems.hex_63.hex_cd.Thm_LateralTheory_EWeil_AbsContPf_AbsoluteContinuitySecondLemma_goal1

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
namespace LateralTheory.EWeil.AbsContPf
theorem _root_.solution (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (q : ℚ_[l]) : ‖a • q‖ = ‖a‖ * ‖q‖ :=
  AbsoluteContinuitySecondLemma.goal1 l a q
end LateralTheory.EWeil.AbsContPf
