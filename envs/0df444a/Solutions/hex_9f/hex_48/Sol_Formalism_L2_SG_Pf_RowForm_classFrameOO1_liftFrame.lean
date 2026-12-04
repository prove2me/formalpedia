-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.classFrameOO1_liftFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:34.900843+00:00
-- url     : https://prove2.me/submissions/33ca2276-ce3e-4d46-9afb-be8f63278c1e

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_78.hex_eb.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryProducts_frame_alg
import Theorems.hex_cb.hex_3a.Thm_Formalism_L2_SG_RealObj_InfCut_hsetU_sub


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
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hP : PtValueC X Y u u' vR i0 i0' νq κ) (hVL : VIndepLiftC X Y u u' i0 i0' κ)
    (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s : LiftT X Y u u' κ R ρ) (hrel : s.1.relevant)
    (hs hs' : X.B.I.Ginf) (hD : Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 hs hs') :
    chiOO X Y u u' s.1 = dVal X Y u u' vR i0 i0' νq hs hs' s.1 := by
  obtain ⟨h0, h0', hD0, hEq⟩ := hP R ρ s hrel
  rw [hVL R ρ s hrel h0 h0' hs hs' hD0 hD] at hEq
  exact ClassFrameUnitaryProducts.frame_alg X u u' (Formalism.L2.SG.RealObj.InfCut.hsetU_sub X u hD.1)
    (Formalism.L2.SG.RealObj.InfCut.hsetU_sub X u' hD.2.1) _ _ _ hEq
end Formalism.L2.SG.Pf.RowForm
