-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.val_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:06:00.310972+00:00
-- url     : https://prove2.me/submissions/d738eb0c-3a55-4f41-9461-6c5b8c15fc39

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution (e : ℤ) : valuation k ((ϖ : k) ^ e) = valuation k (ϖ : k) ^ e := map_zpow₀ _ _ _
end PositivityTheory.ThKEnd.Cusp.LocB
