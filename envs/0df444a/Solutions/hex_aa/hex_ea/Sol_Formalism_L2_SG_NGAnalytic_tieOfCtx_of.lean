-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.tieOfCtx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:52:22.560176+00:00
-- url     : https://prove2.me/submissions/05f9835a-cafd-4a7f-96c1-3ea7c927493f

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (hX : NondegenerateGramTuple) : TieOfCtx := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u u' hctx => ?_⟩
  unfold Ctx at hctx
  obtain ⟨_, _, hct⟩ := hctx
  unfold ConcTie at hct
  obtain ⟨_, _, _, _, _, _, ⟨hb, ψ, h1, h2, h3, h4, h5, h6⟩, _⟩ := hct
  obtain ⟨X0, hX0⟩ := hX D X
  exact ⟨hb, X0, ψ, by unfold MassDataTie; exact ⟨h1, h2, h3, h4, h5, h6, hX0⟩⟩
end Formalism.L2.SG.NGAnalytic
