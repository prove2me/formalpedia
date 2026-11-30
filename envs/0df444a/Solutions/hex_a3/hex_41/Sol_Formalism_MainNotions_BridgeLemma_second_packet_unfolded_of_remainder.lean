-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.second_packet_unfolded_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:54.037391+00:00
-- url     : https://prove2.me/submissions/9b1896bf-b083-4af7-b0a4-aa3418d97467

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_ee.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_second_packet_bound_of_pair_abs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps) (g : UniformConstantsAndStatements.Given)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (a : UniformConstantsAndStatements.AdmC) {C : ℝ} (hP : PX.PairAbsF Fm) (hR : SecondPacketRemainder Fm g a C) :
    UniformConstantsAndStatements.SecondFiltrationHypotheses Fm g a → UniformConstantsAndStatements.ConclusionF2 Fm g C :=
  fun hA => second_packet_bound_of_pair_abs Fm g hP (hR hA)
end Formalism.MainNotions.BridgeLemma
