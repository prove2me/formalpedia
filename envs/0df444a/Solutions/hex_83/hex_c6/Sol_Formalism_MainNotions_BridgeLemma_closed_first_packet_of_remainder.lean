-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.closed_first_packet_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:41.382538+00:00
-- url     : https://prove2.me/submissions/3d56ba4d-6648-4a08-a6eb-cccb53f1c185

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_8b.hex_31.Thm_Formalism_MainNotions_BridgeLemma_first_packet_of_remainder
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (𝒞 : FamClass)
    (h : ∀ (g : UniformConstantsAndStatements.Given) (CNG secondBesselConstant CM Ce cL : ℝ), 0 < cL → ∃ Aw Ch : ℝ, ∀ Cg Cb Cgw Cbw : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      Closed 𝒞 fun Fm _ => FirstPacketRemainder Fm g ⟨CNG, Ch, Cg, Cb, secondBesselConstant, Aw, Cgw, Cbw, CM, Ce, 0, cL⟩ C) :
    UniformConstantsAndStatements.UniformClosedFormStatement 𝒞 := by
  intro g CNG secondBesselConstant CM Ce cL hcL
  obtain ⟨Aw, Ch, H⟩ := h g CNG secondBesselConstant CM Ce cL hcL
  refine ⟨Aw, Ch, fun Cg Cb Cgw Cbw => ?_⟩
  obtain ⟨C, hC, hcl⟩ := H Cg Cb Cgw Cbw
  refine ⟨cL / 2, by linarith, C + 1, by linarith, hcl.imp fun Fm _ _ hR => ?_⟩
  exact first_packet_of_remainder Fm g _ (show cL / 2 < cL by linarith) hR
end Formalism.MainNotions.BridgeLemma
