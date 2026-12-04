-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.ngSizes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:52.599235+00:00
-- url     : https://prove2.me/submissions/f56d8e10-47a7-4640-b863-d767f112ac45

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne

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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGCut
theorem _root_.solution {Cg CT CSt : ℝ} {r f : ℕ} {b rd g TT cSt e1 : ℝ} (h : SizesRec Cg CT r f b rd g TT)
    (h1 : 0 ≤ cSt) (h2 : cSt ≤ b ^ (CSt * ((2 * r + 2 : ℕ) : ℝ) ^ 3 * f)) (h3 : 0 ≤ e1) (h4 : e1 ≤ 2) :
    PN.NGSizes Cg CT CSt r f b rd g TT cSt e1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, h1, h2, h3, h4⟩
end Formalism.L2.SG.NGCut
