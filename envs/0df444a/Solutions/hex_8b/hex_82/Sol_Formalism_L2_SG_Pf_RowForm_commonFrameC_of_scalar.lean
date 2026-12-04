-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.commonFrameC_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T20:31:21.39038+00:00
-- url     : https://prove2.me/submissions/1987b5d6-62e2-4d24-867b-1cec7ddf4a8e

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_a8.hex_ed.Thm_Formalism_L2_SG_Pf_RowForm_commonFrameC_of
import Theorems.hex_29.hex_a2.Thm_Formalism_L2_SG_Pf_RowForm_vIndepLiftC_of
import Theorems.hex_c9.hex_95.Thm_Formalism_L2_SG_Pf_RowForm_commonDFrameC_of_exact
import Theorems.hex_c2.hex_65.Thm_Formalism_L2_SG_Pf_RowForm_commonDFrameExactC_of
import Theorems.hex_3c.hex_23.Thm_Formalism_L2_SG_Pf_RowForm_pairDFrameC_of
import Theorems.hex_6b.hex_77.Thm_Formalism_L2_SG_Pf_RowForm_irrelZeroC_of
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
theorem solution (hP : PtValueC X Y u u' vR i0 i0' νq κ) (hF : OOtNuC X Y u u' νq κ)
    (hNu : Formalism.L2.SG.RealObj.NuQOK X u u' νq) (hVI : Formalism.L2.SG.RealObj.VIndep X u u' 1 i0 i0' νq)
    (hS : ScalarAgreeC X Y u u' κ) (hV : LemmaVLiftC X Y u u' κ) (hAt : AtPtRelevantC X Y u u') :
    CommonFrameC X Y u u' vR i0 i0' νq κ := by
  intros
  apply Formalism.L2.SG.Pf.RowForm.commonFrameC_of
  · assumption
  · apply Formalism.L2.SG.Pf.RowForm.vIndepLiftC_of
    · assumption
    · assumption
    · assumption
  · apply Formalism.L2.SG.Pf.RowForm.commonDFrameC_of_exact
    · apply Formalism.L2.SG.Pf.RowForm.commonDFrameExactC_of
      · assumption
      · apply Formalism.L2.SG.Pf.RowForm.pairDFrameC_of
        · assumption
  · apply Formalism.L2.SG.Pf.RowForm.irrelZeroC_of
    · assumption
    · assumption
