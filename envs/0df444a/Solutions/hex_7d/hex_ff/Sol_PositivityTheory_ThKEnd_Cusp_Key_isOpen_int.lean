-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Key.isOpen_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:04:11.740553+00:00
-- url     : https://prove2.me/submissions/be9b81b9-12e2-450d-a582-184419a2eb88

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped Matrix
open Filter Topology ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.ThKEnd.Cusp.Key
theorem _root_.solution : IsOpen {x : k | valuation k x ≤ 1} := (valuation k).isOpen_integer
end PositivityTheory.ThKEnd.Cusp.Key
