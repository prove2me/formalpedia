-- Prove2me | solution 1 for GlobalTheory.DownLift.GenFinite.gen_of_type_clean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:13.67554+00:00
-- url     : https://prove2.me/submissions/e59fe671-7022-4861-b565-60059962926a

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShapeStatement
import Definitions.hex_b5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevelStatement
import Definitions.hex_15.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevelsStatement
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunAtTypePrimeStatement
import Definitions.hex_95.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunctionsTwistPlaceStatement
import Definitions.hex_94.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelTypeMemSpanTranslates
import Theorems.hex_c7.hex_75.Thm_GlobalTheory_DownLift_GenFinite_mem_span_gen_of_step
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_T_exists_places_thetaFunction_fixedVectorShape
import Theorems.hex_f7.hex_f8.Thm_GlobalTheory_T_localGeneration_thetaFunctions_twistPlace
import Theorems.hex_1c.hex_7f.Thm_GlobalTheory_T_local_generation_thetaFun_at_type_prime
import Theorems.hex_d0.hex_f2.Thm_GlobalTheory_T_thetaFunction_localGeneration_splitPlaceOffLevels
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_T_thetaFunction_local_generation_inertPlace_offLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite
namespace GlobalTheory.DownLift.GenFinite
theorem _root_.solution : GlobalTheory.Hk3.HoweUnram → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.LiftRows.Given R F → R.FullP → ∀ (i : Fin D.R.m) (t : T) (f : WO (Vc D i) (Wc D i) → ℂ), GlobalTheory.DownLift.GenFinite.TypeVec R i t f → GlobalTheory.DownLift.GenFinite.Clean R i t f → f ∈ Submodule.span ℂ (GlobalTheory.DownLift.GenFinite.Gen R i t) := by
  intro hH D G _ _ Pl0 T A Ks _ _ _ R F hG hP i t f hT hC
  obtain ⟨Sb, hL⟩ := GlobalTheory.T.exists_places_thetaFunction_fixedVectorShape D G Pl0 T A Ks R F hG hP i t f hT.1
  refine mem_span_gen_of_step R i t ?_ Sb f ⟨hT.1, fun κ hκ _ => hT.2 κ hκ⟩
    (fun PP a ha tr ε hε _ κ hκ _ => hC PP a ha tr ε hε κ hκ) hL
  intro Sb v hv f hT hC hL
  by_cases hpg : ∃ PP ∈ R.Pg, Over PP v
  · exact GlobalTheory.T.local_generation_thetaFun_at_type_prime D G Pl0 T A Ks R F hG hP i t Sb v hv hpg f hT hC hL
  by_cases hq : ∃ PP ∈ R.Q t, Over PP v
  · exact GlobalTheory.T.localGeneration_thetaFunctions_twistPlace D G Pl0 T A Ks R F hG hP i t Sb v hv (fun PP h ho => hpg ⟨PP, h, ho⟩) hq f hT hC hL
  have hoff : ∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ¬ Over PP v := by
    rintro PP (h | h) ho
    · exact hpg ⟨PP, h, ho⟩
    · exact hq ⟨PP, h, ho⟩
  by_cases hs : ∃ ε e, IsPlaceIdem D v ε ∧ IsSplitIdem D e ∧ e * algebraMap (AF D.host.F) (AE D) ε ≠ 0
  · exact GlobalTheory.T.thetaFunction_localGeneration_splitPlaceOffLevels D G Pl0 T A Ks R F hG hP i t Sb v hv hs hoff f hT hC hL
  · refine GlobalTheory.T.thetaFunction_local_generation_inertPlace_offLevel hH D G Pl0 T A Ks R F hG hP i t Sb v hv ?_ hoff f hT hC hL
    intro ε hε e he
    by_contra hne
    exact hs ⟨ε, e, hε, he, hne⟩
end GlobalTheory.DownLift.GenFinite
