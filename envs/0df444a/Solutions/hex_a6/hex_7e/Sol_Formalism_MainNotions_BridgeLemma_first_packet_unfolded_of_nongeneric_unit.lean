-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.first_packet_unfolded_of_nongeneric_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:30:18.077621+00:00
-- url     : https://prove2.me/submissions/2412bda3-94e6-4168-8e2a-52ae181039b8

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_cb.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_first_packet_bound_of_nongeneric_unit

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
theorem _root_.solution (a : UniformConstantsAndStatements.AdmC) {c C : ℝ} (hc : c < a.cL) (hN : NGOneF Fm g C) :
    UniformConstantsAndStatements.FirstFiltrationHypotheses Fm g a → UniformConstantsAndStatements.ConclusionF1 Fm g c (C + 1) :=
  fun hA => first_packet_bound_of_nongeneric_unit Fm g hc hA.2.1 hA.2.2.2.2.2.2.2 hN
end Formalism.MainNotions.BridgeLemma
