-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.norm_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:13.510413+00:00
-- url     : https://prove2.me/submissions/b0e3cfcc-66fd-4873-b750-ae5d643e162b

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (w : InfinitePlace K) (x : w.Completion) : ‖InfinitePlace.Completion.extensionEmbedding w x‖ = ‖x‖ :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _
end PositivityTheory.ThKEnd.Two
