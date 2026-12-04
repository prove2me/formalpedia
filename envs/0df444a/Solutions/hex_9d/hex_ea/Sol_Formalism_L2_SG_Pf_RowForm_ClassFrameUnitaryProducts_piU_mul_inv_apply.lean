-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.piU_mul_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:36:25.744753+00:00
-- url     : https://prove2.me/submissions/aef397ba-740d-4d24-bdcb-f1b563853405

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts
theorem _root_.solution (u : D.what₂.Word) {s : X.B.I.Ginf} (hs : s ∈ X.SinfU u) (y : X.Vpi u) :
    X.piU u s (X.piU u s⁻¹ y) = y := by
  have hm := (X.piU_rep u).2.1 s hs s⁻¹ (Formalism.L2.SG.RealObj.InfCut.sinfU_inv X u hs)
  rw [mul_inv_cancel, (X.piU_rep u).1] at hm
  show (X.piU u s * X.piU u s⁻¹) y = y
  rw [← hm]
  rfl
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts
