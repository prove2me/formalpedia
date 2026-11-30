-- Prove2me | solution 1 for LateralTheory.E.IterBCPf.IterBC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:51.126556+00:00
-- url     : https://prove2.me/submissions/ce675e92-12a8-4f83-acb6-45dd6275abe6

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_42.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_IterBCPf
import Theorems.hex_e5.hex_57.Thm_LateralTheory_E_IterBCPf_iterLine_of_isPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.IterBCPf
namespace LateralTheory.E.IterBCPf
theorem _root_.solution : IterBC := by
  intro P S X q g hq
  exact iterLine_of_isPullback hq (IsPullback.of_hasPullback g q).flip
end LateralTheory.E.IterBCPf
