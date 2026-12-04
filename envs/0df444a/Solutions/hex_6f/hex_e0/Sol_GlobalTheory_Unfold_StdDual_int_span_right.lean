-- Prove2me | solution 1 for GlobalTheory.Unfold.StdDual.int_span_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:20:27.470356+00:00
-- url     : https://prove2.me/submissions/2eaf31b1-39f9-4c6f-b85c-017a2dc016ae

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularOfLocalStandardLatticeTranslates
import Theorems.hex_2c.hex_46.Thm_GlobalTheory_Unfold_StdDual_cj_mem
import Theorems.hex_3c.hex_eb.Thm_GlobalTheory_Unfold_StdDual_h_add_right
import Theorems.hex_97.hex_79.Thm_GlobalTheory_Unfold_StdDual_h_smul_right
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_Unfold_StdDual_h_zero_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_94.hex_e5.Thm_GlobalTheory_HL_StrongApprox_cj_mem
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem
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
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.StdDual
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.Unfold.StdDual
theorem _root_.solution (x : V) (S : Set V) (hS : ∀ y ∈ S, H.h x y ∈ M.L.O) :
    ∀ y ∈ Submodule.span M.L.O S, H.h x y ∈ M.L.O := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h => exact hS y h
  | zero => rw [h_zero_right]; exact M.L.O.zero_mem
  | add y z _ _ h1 h2 => rw [h_add_right]; exact M.L.O.add_mem h1 h2
  | smul c y _ h =>
    rw [show (c • y : V) = (c : E) • y from rfl, h_smul_right]
    exact M.L.O.mul_mem (cj_mem c.2) h
end GlobalTheory.Unfold.StdDual
