-- Prove2me | solution 1 for GlobalTheory.Unfold.RowCls.nrat_fvec_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:30.590847+00:00
-- url     : https://prove2.me/submissions/c41f8c2a-ca21-4dc4-adb9-f9d99d4b31be

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_77.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCoset
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_Unfold_RowCls_mem_orth_Xsp
import Theorems.hex_40.hex_49.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.RowCls
variable {D : D7}
namespace GlobalTheory.Unfold.RowCls
theorem _root_.solution {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NRat F) (i : Fin (D.R.rS + 1)) : n (F.fl.fvec i) - F.fl.fvec i ∈ Xsp F := by
  induction i using Fin.lastCases with
  | last =>
    rw [FlagG.fvec, Fin.snoc_last]
    exact hn.2.2 _ (mem_orth_Xsp F _ F.fl.z_orth)
  | cast a =>
    rw [FlagG.fvec, Fin.snoc_castSucc]
    have h1 : F.fl.e a ∈ Xflag F (a.1 + 1) :=
      Submodule.subset_span ⟨a, by show a.1 < a.1 + 1; omega, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range _ _) (hn.2.1 a.1 _ h1)
end GlobalTheory.Unfold.RowCls
