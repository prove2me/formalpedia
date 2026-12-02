-- Prove2me | solution 1 for LateralTheory.E.SpreadPf.Cut.Spread_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:49:54.217667+00:00
-- url     : https://prove2.me/submissions/bc4fef09-6d60-479b-be69-2fa8ddb7ffd4

import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
import Theorems.hex_51.hex_06.Thm_LateralTheory_E_SpreadPf_Cut_EtSpreads_of
import Theorems.hex_1d.hex_5f.Thm_LateralTheory_E_SpreadPf_Spread_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Cut
namespace LateralTheory.E.SpreadPf.Cut
theorem _root_.solution (hF : FPSpreads) (hS : EtStage) : LateralTheory.E.DescendPf.Spread :=
  LateralTheory.E.SpreadPf.Spread_of (EtSpreads_of hF hS)
end LateralTheory.E.SpreadPf.Cut
