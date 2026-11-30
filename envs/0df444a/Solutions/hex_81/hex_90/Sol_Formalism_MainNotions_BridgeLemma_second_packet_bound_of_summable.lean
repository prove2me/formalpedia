-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.second_packet_bound_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:41:20.501066+00:00
-- url     : https://prove2.me/submissions/9d0f5a1b-1f7d-4817-80b9-e7416f3ad2d1

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit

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
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (large₂ : SizeData₂ D) {C : ℝ}
    (hS : ∀ u : D.what₂.Word, Summable (fun p : D.s.Pair u u => ‖D.s.pval p‖))
    (hb : ∀ u : D.what₂.Word, ‖(gaG D : ℂ) * ∑' p : UnitaryVolumeMass.scalG D u u, D.s.pval p.1‖ ≤
      Real.exp (C * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * (D.duS u : ℝ) ^ 2 / D.what₂.Dstar) :
    UnitaryVolumeMass.GenericScalarPairSum D large₂ C :=
  fun u => ⟨(Summable.of_norm (hS u)).subtype _, hb u⟩
end Formalism.MainNotions.BridgeLemma
