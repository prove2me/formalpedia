-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.stepVanishPinned_of_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:02:00.198429+00:00
-- url     : https://prove2.me/submissions/98db3aa1-c526-47c2-af2a-03f834df2763

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_ac.hex_33.Thm_Formalism_L2_SG_NGAnalytic_ampVanish_of_term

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
theorem _root_.solution (h : StepTermVanish) : StepVanishPinned := by
  intro Cg cb Cw cT CT C0
  obtain ⟨C'₀, Cl₀, h1⟩ := h Cg cb Cw cT CT C0
  exact ⟨C'₀, Cl₀, fun C' Cl hC hL D large₂ X Y u u' hctx ν hν =>
    ampVanish_of_term Y u u' ν (h1 C' Cl hC hL D large₂ X Y u u' hctx ν hν)⟩
end Formalism.L2.SG.NGAnalytic
