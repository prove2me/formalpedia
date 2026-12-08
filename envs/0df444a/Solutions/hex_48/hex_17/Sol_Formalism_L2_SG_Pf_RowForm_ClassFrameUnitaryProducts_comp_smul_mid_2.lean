-- Prove2me | solution 2 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.comp_smul_mid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:32:55.089496+00:00
-- url     : https://prove2.me/submissions/49751a51-25ff-4241-b230-c03d56896cec

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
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
theorem solution (u u' : D.what₂.Word) (h h' : X.B.I.Ginf) (O : X.Vpi u' →L[ℂ] X.Vpi u) (a : ℂ) :
    (X.piU u h⁻¹).comp ((a • O).comp (X.piU u' h')) = a • (X.piU u h⁻¹).comp (O.comp (X.piU u' h')) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
