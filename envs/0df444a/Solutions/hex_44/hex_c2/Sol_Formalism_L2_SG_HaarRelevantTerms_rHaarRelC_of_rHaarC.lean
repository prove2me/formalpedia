-- Prove2me | solution 1 for Formalism.L2.SG.HaarRelevantTerms.rHaarRelC_of_rHaarC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:17:39.688904+00:00
-- url     : https://prove2.me/submissions/45a8a88b-a6e7-480c-b61e-de76b83bb699

import Mathlib
import Definitions.hex_8b.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarPushforward
import Definitions.hex_11.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapConjOfBounded
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.CovariantRepresentation Formalism.L2.SG.HaarPushforward
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HaarRelevantTerms
namespace Formalism.L2.SG.HaarRelevantTerms
theorem _root_.solution (h : RHaarC) : RHaarRelC := fun D X Y u u' t _ => h D X Y u u' t
end Formalism.L2.SG.HaarRelevantTerms
