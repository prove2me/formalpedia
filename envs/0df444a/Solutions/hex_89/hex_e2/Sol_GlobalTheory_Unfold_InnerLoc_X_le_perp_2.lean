-- Prove2me | solution 2 for GlobalTheory.Unfold.InnerLoc.X_le_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:09.71869+00:00
-- url     : https://prove2.me/submissions/bea213f0-90d1-42e0-bc09-99b848fd5120

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_42.hex_ae.Thm_GlobalTheory_Unfold_InnerLoc_hP_smul_right
import Theorems.hex_5b.hex_5b.Thm_GlobalTheory_Unfold_InnerLoc_hP_add_right
import Theorems.hex_f6.hex_6a.Thm_GlobalTheory_Unfold_InnerLoc_hP_zero_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
namespace GlobalTheory.Unfold.InnerLoc
theorem _root_.solution (Fr : LocNG.FrameD (locH Z p) D.R.rS) :
    (locH Z p).X Fr.f ≤ (locH Z p).perp ((locH Z p).X Fr.f) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  change ∀ x ∈ (locH Z p).X Fr.f, (locH Z p).h (Fr.f a.castSucc) x = 0
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    exact Fr.h_iso _ _ (Or.inl (Fin.castSucc_lt_last a).ne)
  | zero => exact hP_zero_right Z p _
  | add y y' _ _ h1 h2 => rw [hP_add_right, h1, h2, add_zero]
  | smul c y _ h1 => rw [hP_smul_right, h1, mul_zero]
end GlobalTheory.Unfold.InnerLoc
